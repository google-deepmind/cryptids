/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BusyBeaver.Basic
public import BusyBeaver.Bridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Busy Beaver Holdout `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`

`IsNotHalt` proof for `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`.

A *visit* `V s s'` enters the right half-tape `s` in state `B` on its first cell and
leaves in state `C` one cell to its left, having replaced `s` by `s'`. Seven local rules
(`v01` .. `v1101100`) express visits to longer half-tapes through visits to shorter ones.
With the 4-cell blocks `D = 1100`, `o = 0110`, `i = 0010`, a visit acts on `{o, i}`-words as a
binary increment, and `V (D x) = D (V (V x))`. At the top level one round maps the right
half-tape `u` to `0 (V u)`; with `P = 00110` and `G = 0011100`, four rounds map
`P^j G x` to `P^(j+1) G l` whenever `s = V x` and `V (110 s) = D l` (`epoch`).

Half-tapes are represented by words over `{D, o, i}` in which each `D` also records one
pending visit to the rest (`Rep`). If `t` represents `s` and the integer rewriting
`paintw`/`painta` started at `a` is safe on `t`, then `V (110 s) = D l` exists and
`V^(a-3) l` is represented by the rewritten word followed by the binary digits of the final
integer (`visit_lemma`). Starting each epoch at `a = 4` gives the word map `Phi`. The words
`Phi^n [o, o]` are safe for `n < 25` by kernel computation; from `n = 25` on they satisfy
`InvW` (a fixed prefix of 1296 letters, a fixed suffix of 384 letters and a linear balance
inequality), which is closed under `Phi` and implies safety.
-/

namespace BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_1RB0RE

open Turing

@[expose] public section

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

end

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

/-! ## Words and the integer rewriting -/

private inductive Letter where
  | D
  | o
  | i
  deriving DecidableEq

private abbrev Word := List Letter

private def painta : ℤ → Word → ℤ
  | a, [] => a
  | a, .D :: t => painta (2 * a - 2) t
  | a, .o :: t => painta (2 * a) t
  | a, .i :: t => painta ((a - 1) / 2) t

private def paintw : ℤ → Word → Word
  | _, [] => []
  | a, .D :: t => .D :: paintw (2 * a - 2) t
  | a, .o :: t => .D :: paintw (2 * a) t
  | a, .i :: t => (if a % 2 = 0 then .i else .o) :: paintw ((a - 1) / 2) t

/-- The low `k` binary digits of `u`, least significant first (`0 ↦ o`, `1 ↦ i`). -/
private def lowbits : ℕ → ℕ → Word
  | 0, _ => []
  | k + 1, u => (if u % 2 = 0 then .o else .i) :: lowbits k (u / 2)

/-- The binary digits of `n` without the leading one, least significant first. -/
private def bits (n : ℕ) : Word := lowbits n.log2 n

private def Phi (t : Word) : Word := paintw 4 t ++ bits (painta 4 t).toNat

private def iterPhi : ℕ → Word → Word
  | 0, t => t
  | n + 1, t => iterPhi n (Phi t)

private def Safe : ℤ → Word → Prop
  | a, [] => 3 ≤ a
  | a, .D :: t => 3 ≤ a ∧ Safe (2 * a - 2) t
  | a, .o :: t => 3 ≤ a ∧ Safe (2 * a) t
  | a, .i :: t => 7 ≤ a ∧ Safe ((a - 1) / 2) t

private def safeb : ℤ → Word → Bool
  | a, [] => decide (3 ≤ a)
  | a, .D :: t => decide (3 ≤ a) && safeb (2 * a - 2) t
  | a, .o :: t => decide (3 ≤ a) && safeb (2 * a) t
  | a, .i :: t => decide (7 ≤ a) && safeb ((a - 1) / 2) t

private def allSafe : ℕ → Word → Bool
  | 0, _ => true
  | n + 1, t => safeb 4 t && allSafe n (Phi t)

private def balE : ℤ → Word → ℤ
  | e, [] => e
  | e, .D :: t => balE e t
  | e, .o :: t => balE e t
  | e, .i :: t => balE (2 * e) t

private def balx : ℤ → ℤ → Word → ℤ
  | _, x, [] => x
  | e, x, .D :: t => balx e (2 * x) t
  | e, x, .o :: t => balx e (2 * x - 2 * e) t
  | e, x, .i :: t => balx (2 * e) (x - 4 * e) t

private def mu : ℤ → Word → ℤ
  | m, [] => m
  | m, .D :: t => mu (2 * m) t
  | m, .o :: t => mu (2 * m) t
  | m, .i :: t => mu m t

private def fc : ℤ → ℤ → Word → ℤ
  | f, _, [] => f
  | f, a, .D :: t => fc f (2 * a - 2) t
  | f, a, .o :: t => fc f (2 * a) t
  | f, a, .i :: t => fc (if a % 2 = 0 then f else 2 * f) ((a - 1) / 2) t

private def cntI : Word → ℕ
  | [] => 0
  | .D :: t => cntI t
  | .o :: t => cntI t
  | .i :: t => cntI t + 1

private def cntD : Word → ℕ
  | [] => 0
  | .D :: t => cntD t + 1
  | .o :: t => cntD t + 1
  | .i :: t => cntD t

private def conv : ℤ → Word → ℕ
  | _, [] => 0
  | a, .D :: t => conv (2 * a - 2) t
  | a, .o :: t => conv (2 * a) t
  | a, .i :: t => (if a % 2 = 0 then 0 else 1) + conv ((a - 1) / 2) t

private def lb : ℕ → ℤ → Word → ℕ
  | _, _, [] => 0
  | e, β, .D :: t => lb (e + 1) (2 * β - 2) t
  | e, β, .o :: t => lb (e + 1) (2 * β) t
  | 0, _, .i :: t => lb 0 0 t
  | e + 1, β, .i :: t => (if β % 2 = 0 then 0 else 1) + lb e ((β - 1) / 2) t

/-! ### Elementary facts -/

private theorem half_bounds (a : ℤ) : a - 2 ≤ 2 * ((a - 1) / 2) ∧ 2 * ((a - 1) / 2) ≤ a - 1 := by
  omega

private theorem safeb_sound : ∀ (t : Word) (a : ℤ), safeb a t = true → Safe a t
  | [], a, h => by simpa [safeb, Safe] using h
  | .D :: t, a, h => by
    simp only [safeb, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, safeb_sound t _ h.2⟩
  | .o :: t, a, h => by
    simp only [safeb, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, safeb_sound t _ h.2⟩
  | .i :: t, a, h => by
    simp only [safeb, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, safeb_sound t _ h.2⟩

private theorem allSafe_sound : ∀ (n : ℕ) (t : Word), allSafe n t = true →
    ∀ m < n, Safe 4 (iterPhi m t)
  | 0, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | n + 1, t, h, m, hm => by
    simp only [allSafe, Bool.and_eq_true] at h
    rcases m with _ | m
    · exact safeb_sound t 4 h.1
    · exact allSafe_sound n (Phi t) h.2 m (by omega)

private theorem iterPhi_add : ∀ (n m : ℕ) (t : Word), iterPhi (n + m) t = iterPhi m (iterPhi n t)
  | 0, m, t => by simp [iterPhi]
  | n + 1, m, t => by
    rw [Nat.add_right_comm]
    exact iterPhi_add n m (Phi t)

private theorem painta_app : ∀ (t1 t2 : Word) (a : ℤ),
    painta a (t1 ++ t2) = painta (painta a t1) t2
  | [], _, _ => rfl
  | .D :: t1, t2, _ => painta_app t1 t2 _
  | .o :: t1, t2, _ => painta_app t1 t2 _
  | .i :: t1, t2, _ => painta_app t1 t2 _

private theorem paintw_app : ∀ (t1 t2 : Word) (a : ℤ),
    paintw a (t1 ++ t2) = paintw a t1 ++ paintw (painta a t1) t2
  | [], _, _ => rfl
  | .D :: t1, t2, _ => congrArg (List.cons _) (paintw_app t1 t2 _)
  | .o :: t1, t2, _ => congrArg (List.cons _) (paintw_app t1 t2 _)
  | .i :: t1, t2, _ => congrArg (List.cons _) (paintw_app t1 t2 _)

private theorem balE_app : ∀ (t1 t2 : Word) (e : ℤ), balE e (t1 ++ t2) = balE (balE e t1) t2
  | [], _, _ => rfl
  | .D :: t1, t2, _ => balE_app t1 t2 _
  | .o :: t1, t2, _ => balE_app t1 t2 _
  | .i :: t1, t2, _ => balE_app t1 t2 _

private theorem balx_app : ∀ (t1 t2 : Word) (e x : ℤ),
    balx e x (t1 ++ t2) = balx (balE e t1) (balx e x t1) t2
  | [], _, _, _ => rfl
  | .D :: t1, t2, _, _ => balx_app t1 t2 _ _
  | .o :: t1, t2, _, _ => balx_app t1 t2 _ _
  | .i :: t1, t2, _, _ => balx_app t1 t2 _ _

private theorem mu_app : ∀ (t1 t2 : Word) (m : ℤ), mu m (t1 ++ t2) = mu (mu m t1) t2
  | [], _, _ => rfl
  | .D :: t1, t2, _ => mu_app t1 t2 _
  | .o :: t1, t2, _ => mu_app t1 t2 _
  | .i :: t1, t2, _ => mu_app t1 t2 _

private theorem cntI_app : ∀ (t1 t2 : Word), cntI (t1 ++ t2) = cntI t1 + cntI t2
  | [], _ => by simp [cntI]
  | .D :: t1, t2 => by simp only [List.cons_append, cntI]; exact cntI_app t1 t2
  | .o :: t1, t2 => by simp only [List.cons_append, cntI]; exact cntI_app t1 t2
  | .i :: t1, t2 => by simp only [List.cons_append, cntI]; rw [cntI_app t1 t2]; omega

private theorem cntD_app : ∀ (t1 t2 : Word), cntD (t1 ++ t2) = cntD t1 + cntD t2
  | [], _ => by simp [cntD]
  | .D :: t1, t2 => by simp only [List.cons_append, cntD]; rw [cntD_app t1 t2]; omega
  | .o :: t1, t2 => by simp only [List.cons_append, cntD]; rw [cntD_app t1 t2]; omega
  | .i :: t1, t2 => by simp only [List.cons_append, cntD]; exact cntD_app t1 t2

private theorem conv_app : ∀ (t1 t2 : Word) (a : ℤ),
    conv a (t1 ++ t2) = conv a t1 + conv (painta a t1) t2
  | [], _, _ => by simp [conv, painta]
  | .D :: t1, t2, _ => conv_app t1 t2 _
  | .o :: t1, t2, _ => conv_app t1 t2 _
  | .i :: t1, t2, a => by
    simp only [List.cons_append, conv, painta]
    rw [conv_app t1 t2]
    omega

private theorem balE_pow : ∀ (t : Word) (e : ℤ), balE e t = e * 2 ^ cntI t
  | [], e => by simp [balE, cntI]
  | .D :: t, e => by simp only [balE, cntI]; exact balE_pow t e
  | .o :: t, e => by simp only [balE, cntI]; exact balE_pow t e
  | .i :: t, e => by simp only [balE, cntI]; rw [balE_pow t]; ring

private theorem mu_pow : ∀ (t : Word) (m : ℤ), mu m t = m * 2 ^ cntD t
  | [], m => by simp [mu, cntD]
  | .D :: t, m => by simp only [mu, cntD]; rw [mu_pow t]; ring
  | .o :: t, m => by simp only [mu, cntD]; rw [mu_pow t]; ring
  | .i :: t, m => by simp only [mu, cntD]; exact mu_pow t m

private theorem fc_pow : ∀ (t : Word) (f a : ℤ), fc f a t = f * 2 ^ conv a t
  | [], f, a => by simp [fc, conv]
  | .D :: t, f, a => by simp only [fc, conv]; exact fc_pow t f _
  | .o :: t, f, a => by simp only [fc, conv]; exact fc_pow t f _
  | .i :: t, f, a => by
    simp only [fc, conv]
    rw [fc_pow t]
    split_ifs <;> ring

private theorem balE_pos (t : Word) (e : ℤ) (he : 0 < e) : 0 < balE e t := by
  rw [balE_pow]; positivity

private theorem cntD_paintw : ∀ (t : Word) (a : ℤ), cntD (paintw a t) = cntD t + conv a t
  | [], _ => rfl
  | .D :: t, a => by simp only [paintw, cntD, conv]; rw [cntD_paintw t]; omega
  | .o :: t, a => by simp only [paintw, cntD, conv]; rw [cntD_paintw t]; omega
  | .i :: t, a => by
    simp only [paintw, conv]
    split_ifs <;> simp only [cntD] <;> rw [cntD_paintw t] <;> omega

private theorem cntI_paintw : ∀ (t : Word) (a : ℤ), cntI (paintw a t) + conv a t = cntI t
  | [], _ => rfl
  | .D :: t, a => by simp only [paintw, cntI, conv]; exact cntI_paintw t _
  | .o :: t, a => by simp only [paintw, cntI, conv]; exact cntI_paintw t _
  | .i :: t, a => by
    simp only [paintw, conv]
    have := cntI_paintw t ((a - 1) / 2)
    split_ifs <;> simp only [cntI] <;> omega

private theorem lowbits_cnt : ∀ (k u : ℕ), cntD (lowbits k u) + cntI (lowbits k u) = k
  | 0, _ => rfl
  | k + 1, u => by
    have := lowbits_cnt k (u / 2)
    simp only [lowbits]
    split_ifs <;> simp only [cntD, cntI] <;> omega

private theorem bits_one : bits 1 = [] := by
  simp [bits, Nat.log2_def, lowbits]

private theorem bits_two_mul {n : ℕ} (hn : 1 ≤ n) : bits (2 * n) = .o :: bits n := by
  change lowbits (2 * n).log2 (2 * n) = .o :: lowbits n.log2 n
  rw [Nat.log2_two_mul (by omega)]
  change (if 2 * n % 2 = 0 then Letter.o else Letter.i) :: lowbits n.log2 (2 * n / 2) = _
  have h1 : 2 * n % 2 = 0 := by omega
  have h2 : 2 * n / 2 = n := by omega
  simp only [h1, h2, ↓reduceIte]

private theorem bits_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) : bits (2 * n + 1) = .i :: bits n := by
  have h0 : 2 ≤ 2 * n + 1 := by omega
  have h1 : ¬ (2 * n + 1) % 2 = 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  change lowbits (2 * n + 1).log2 (2 * n + 1) = .i :: lowbits n.log2 n
  rw [Nat.log2_def (2 * n + 1)]
  simp only [h0, h2, ↓reduceIte]
  change (if (2 * n + 1) % 2 = 0 then Letter.o else Letter.i) ::
    lowbits n.log2 ((2 * n + 1) / 2) = _
  simp only [h1, h2, ↓reduceIte]

private theorem bits_split : ∀ (k r b : ℕ), 1 ≤ b → r < 2 ^ k →
    bits (b * 2 ^ k + r) = lowbits k r ++ bits b
  | 0, r, b, _, hr => by
    have : r = 0 := by simpa using hr
    subst this
    simp [lowbits]
  | k + 1, r, b, hb, hr => by
    have hpos : 1 ≤ b * 2 ^ k + r / 2 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 1 ≤ b * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hr2 : r / 2 < 2 ^ k := by rw [pow_succ] at hr; omega
    have ih := bits_split k (r / 2) b hb hr2
    have hb2 : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by rw [pow_succ]; ring
    by_cases hev : r % 2 = 0
    · have : b * 2 ^ (k + 1) + r = 2 * (b * 2 ^ k + r / 2) := by omega
      rw [this, bits_two_mul hpos, ih]
      simp only [lowbits, hev, ↓reduceIte, List.cons_append]
    · have : b * 2 ^ (k + 1) + r = 2 * (b * 2 ^ k + r / 2) + 1 := by omega
      rw [this, bits_two_mul_add_one hpos, ih]
      simp only [lowbits, hev, ↓reduceIte, List.cons_append]

private theorem lb_sound : ∀ (t : Word) (e : ℕ) (β a u : ℤ), a = 2 ^ e * u + β →
    lb e β t ≤ conv a t
  | [], _, _, _, _, _ => by simp [lb]
  | .D :: t, e, β, a, u, ha => by
    simp only [lb, conv]
    exact lb_sound t (e + 1) _ _ u (by rw [ha, pow_succ]; ring)
  | .o :: t, e, β, a, u, ha => by
    simp only [lb, conv]
    exact lb_sound t (e + 1) _ _ u (by rw [ha, pow_succ]; ring)
  | .i :: t, 0, β, a, u, ha => by
    simp only [lb, conv]
    have := lb_sound t 0 0 ((a - 1) / 2) ((a - 1) / 2) (by simp)
    omega
  | .i :: t, e + 1, β, a, u, ha => by
    simp only [lb, conv]
    generalize hv : 2 ^ e * u = v
    have ha' : a = 2 * v + β := by rw [ha, pow_succ, ← hv]; ring
    have hpar : (a % 2 = 0) ↔ (β % 2 = 0) := by omega
    have hh : (a - 1) / 2 = 2 ^ e * u + (β - 1) / 2 := by rw [hv]; omega
    have := lb_sound t e ((β - 1) / 2) ((a - 1) / 2) u hh
    by_cases hb : β % 2 = 0
    · have hb' : a % 2 = 0 := hpar.mpr hb
      simp only [hb, hb', ↓reduceIte]; omega
    · have hb' : ¬ a % 2 = 0 := fun h => hb (hpar.mp h)
      simp only [hb, hb', ↓reduceIte]; omega

private theorem balx_pos : ∀ (t : Word) (e x : ℤ), 0 < e → 0 < balx e x t → 0 < x
  | [], _, _, _, h => h
  | .D :: t, e, x, he, h => by
    have := balx_pos t e _ he h; omega
  | .o :: t, e, x, he, h => by
    have := balx_pos t e _ he h; omega
  | .i :: t, e, x, he, h => by
    have := balx_pos t (2 * e) _ (by omega) h; omega

private theorem safe_of_bal : ∀ (t : Word) (a e x : ℤ), 0 < e → 5 * x + 2 * e ≤ a * e →
    0 < balx e x t → Safe a t
  | [], a, e, x, he, ha, h => by
    have hx : 0 < x := h
    have : 2 * e < a * e := by linarith
    have : 2 < a := lt_of_mul_lt_mul_right this he.le
    change 3 ≤ a
    omega
  | .D :: t, a, e, x, he, ha, h => by
    have hx := balx_pos t e _ he h
    have : 2 * e < a * e := by linarith
    have : 2 < a := lt_of_mul_lt_mul_right this he.le
    refine ⟨by omega, safe_of_bal t _ e (2 * x) he ?_ h⟩
    linarith
  | .o :: t, a, e, x, he, ha, h => by
    have hx := balx_pos t e _ he h
    have : 2 * e < a * e := by linarith
    have : 2 < a := lt_of_mul_lt_mul_right this he.le
    refine ⟨by omega, safe_of_bal t _ e (2 * x - 2 * e) he ?_ h⟩
    linarith
  | .i :: t, a, e, x, he, ha, h => by
    have hx := balx_pos t (2 * e) _ (by omega) h
    have : 22 * e < a * e := by linarith
    have : 22 < a := lt_of_mul_lt_mul_right this he.le
    have hh := half_bounds a
    have h2 : (a - 2) * e ≤ 2 * ((a - 1) / 2) * e := mul_le_mul_of_nonneg_right hh.1 he.le
    refine ⟨by omega, safe_of_bal t _ (2 * e) (x - 4 * e) (by omega) ?_ h⟩
    nlinarith

private theorem balx_lin : ∀ (t : Word) (e x e2 x2 k1 k2 : ℤ),
    balx (k1 * e + k2 * e2) (k1 * x + k2 * x2) t = k1 * balx e x t + k2 * balx e2 x2 t
  | [], _, _, _, _, _, _ => rfl
  | .D :: t, e, x, e2, x2, k1, k2 => by
    change balx (k1 * e + k2 * e2) (2 * (k1 * x + k2 * x2)) t =
      k1 * balx e (2 * x) t + k2 * balx e2 (2 * x2) t
    rw [show 2 * (k1 * x + k2 * x2) = k1 * (2 * x) + k2 * (2 * x2) by ring]
    exact balx_lin t _ _ _ _ _ _
  | .o :: t, e, x, e2, x2, k1, k2 => by
    change balx (k1 * e + k2 * e2) (2 * (k1 * x + k2 * x2) - 2 * (k1 * e + k2 * e2)) t =
      k1 * balx e (2 * x - 2 * e) t + k2 * balx e2 (2 * x2 - 2 * e2) t
    rw [show 2 * (k1 * x + k2 * x2) - 2 * (k1 * e + k2 * e2) =
      k1 * (2 * x - 2 * e) + k2 * (2 * x2 - 2 * e2) by ring]
    exact balx_lin t _ _ _ _ _ _
  | .i :: t, e, x, e2, x2, k1, k2 => by
    change balx (2 * (k1 * e + k2 * e2)) (k1 * x + k2 * x2 - 4 * (k1 * e + k2 * e2)) t =
      k1 * balx (2 * e) (x - 4 * e) t + k2 * balx (2 * e2) (x2 - 4 * e2) t
    rw [show 2 * (k1 * e + k2 * e2) = k1 * (2 * e) + k2 * (2 * e2) by ring,
      show k1 * x + k2 * x2 - 4 * (k1 * e + k2 * e2) =
        k1 * (x - 4 * e) + k2 * (x2 - 4 * e2) by ring]
    exact balx_lin t _ _ _ _ _ _

private theorem balx_split (t : Word) (e x : ℤ) :
    balx e x t = e * balx 1 0 t + x * balx 0 1 t := by
  rw [← balx_lin]; congr 1 <;> ring

private theorem balE_split (t : Word) (e : ℤ) : balE e t = e * balE 1 t := by
  rw [balE_pow, balE_pow]; ring

/-! ### Closure of the invariant -/

private theorem lower (bb : ℤ) : ∀ (t : Word) (a e x m : ℤ), 0 < e →
    x + 2 * e ≤ a * e - bb * m →
    balx e x t + 2 * balE e t ≤ painta a t * balE e t - bb * mu m t
  | [], _, _, _, _, _, h => h
  | .D :: t, a, e, x, m, he, h => by
    simp only [balx, balE, painta, mu]
    exact lower bb t _ _ _ _ he (by linarith)
  | .o :: t, a, e, x, m, he, h => by
    simp only [balx, balE, painta, mu]
    exact lower bb t _ _ _ _ he (by linarith)
  | .i :: t, a, e, x, m, he, h => by
    simp only [balx, balE, painta, mu]
    have hh := half_bounds a
    have h2 : (a - 2) * e ≤ 2 * ((a - 1) / 2) * e := mul_le_mul_of_nonneg_right hh.1 he.le
    exact lower bb t _ _ _ _ (by omega) (by linarith)

private theorem upper (bb : ℤ) : ∀ (t : Word) (a e m : ℤ), 0 < e → a * e < (bb + 1) * m →
    painta a t * balE e t < (bb + 1) * mu m t
  | [], _, _, _, _, h => h
  | .D :: t, a, e, m, he, h => by
    simp only [balE, painta, mu]
    exact upper bb t _ _ _ he (by linarith)
  | .o :: t, a, e, m, he, h => by
    simp only [balE, painta, mu]
    exact upper bb t _ _ _ he (by linarith)
  | .i :: t, a, e, m, he, h => by
    simp only [balE, painta, mu]
    have hh := half_bounds a
    have h2 : 2 * ((a - 1) / 2) * e ≤ (a - 1) * e := mul_le_mul_of_nonneg_right hh.2 he.le
    exact upper bb t _ _ _ (by omega) (by linarith)

private theorem amplify (bb : ℤ) : ∀ (t : Word) (a e x m e' y f : ℤ),
    0 < e → 0 < e' → 1 ≤ f → e = f * e' →
    f * (x + (a * e - bb * m) - 2 * e) ≤ 2 * y →
    balE e t = fc f a t * balE e' (paintw a t) ∧
    fc f a t * (balx e x t + (painta a t * balE e t - bb * mu m t) - 2 * balE e t) ≤
      2 * balx e' y (paintw a t)
  | [], _, _, _, _, _, _, _, _, _, _, hee, h => ⟨hee, h⟩
  | .D :: t, a, e, x, m, e', y, f, he, he', hf, hee, h => by
    simp only [balE, fc, paintw, balx, painta, mu]
    exact amplify bb t _ _ _ _ _ _ _ he he' hf hee (by linarith)
  | .o :: t, a, e, x, m, e', y, f, he, he', hf, hee, h => by
    simp only [balE, fc, paintw, balx, painta, mu]
    exact amplify bb t _ _ _ _ _ _ _ he he' hf hee (by linarith)
  | .i :: t, a, e, x, m, e', y, f, he, he', hf, hee, h => by
    have he'e : e' ≤ e := by rw [hee]; nlinarith
    have hfe : e' ≤ f * e := by nlinarith
    by_cases hev : a % 2 = 0
    · simp only [balE, fc, paintw, balx, painta, mu, hev, ↓reduceIte]
      have h2 : 2 * ((a - 1) / 2) = a - 2 := by omega
      have key : f * ((a - 1) / 2 * (2 * e)) = f * ((a - 2) * e) := by
        rw [show (a - 1) / 2 * (2 * e) = 2 * ((a - 1) / 2) * e by ring, h2]
      exact amplify bb t _ _ _ _ _ _ _ (by omega) (by omega) hf (by rw [hee]; ring)
        (by linarith)
    · simp only [balE, fc, paintw, balx, painta, mu, hev, ↓reduceIte]
      have h2 : 2 * ((a - 1) / 2) = a - 1 := by omega
      have key : 2 * f * ((a - 1) / 2 * (2 * e)) = 2 * f * ((a - 1) * e) := by
        rw [show (a - 1) / 2 * (2 * e) = 2 * ((a - 1) / 2) * e by ring, h2]
      exact amplify bb t _ _ _ _ _ _ _ (by omega) he' (by omega) (by rw [hee]; ring)
        (by linarith)

private theorem lowbits_bal (mm : ℤ) (hmm : 2 ≤ mm) : ∀ (k u : ℕ) (e y : ℤ), 0 < e →
    u < 2 ^ k → ((mm + 4) * u + mm) * e ≤ y →
    mm * balE e (lowbits k u) ≤ balx e y (lowbits k u)
  | 0, u, e, y, _, hu, hy => by
    have : u = 0 := by simpa using hu
    subst this
    simpa [lowbits, balE, balx] using hy
  | k + 1, u, e, y, he, hu, hy => by
    have hu2 : u / 2 < 2 ^ k := by rw [pow_succ] at hu; omega
    have hJ : (0 : ℤ) ≤ ((u / 2 : ℕ) : ℤ) := by positivity
    have h1 : 0 ≤ ((u / 2 : ℕ) : ℤ) * e := mul_nonneg hJ he.le
    have h2 : 0 ≤ mm * ((u / 2 : ℕ) : ℤ) * e :=
      mul_nonneg (mul_nonneg (by omega) hJ) he.le
    have h3 : 2 * e ≤ mm * e := mul_le_mul_of_nonneg_right hmm he.le
    by_cases hev : u % 2 = 0
    · simp only [lowbits, hev, ↓reduceIte, balE, balx]
      apply lowbits_bal mm hmm k (u / 2) e (2 * y - 2 * e) he hu2
      have hj : (u : ℤ) = 2 * ((u / 2 : ℕ) : ℤ) := by omega
      rw [hj] at hy
      nlinarith
    · simp only [lowbits, hev, ↓reduceIte, balE, balx]
      apply lowbits_bal mm hmm k (u / 2) (2 * e) (y - 4 * e) (by omega) hu2
      have hj : (u : ℤ) = 2 * ((u / 2 : ℕ) : ℤ) + 1 := by omega
      rw [hj] at hy
      nlinarith

private theorem tau_bal_gen (mm : ℤ) (t : Word) (e y : ℤ) (he : 0 < e)
    (h1 : 4 * balE 1 t ≤ balx 1 0 t + mm * balx 0 1 t) (h2 : 0 ≤ balx 0 1 t)
    (hy : mm * e ≤ y) : 4 * balE e t ≤ balx e y t := by
  rw [balE_split t e, balx_split t e y]
  nlinarith [mul_le_mul_of_nonneg_left h1 he.le, mul_le_mul_of_nonneg_right hy h2]

private def InvW (bb : ℤ) (n0 : ℕ) (nn : ℤ) (wq wtau : Word) (t : Word) : Prop :=
  (∃ r, t = wq ++ r ++ wtau) ∧ cntI t + n0 ≤ cntD t ∧ 4 * balE nn t ≤ balx nn (2 * nn - bb) t

private theorem InvW_safe {bb : ℤ} {n0 : ℕ} {nn : ℤ} {wq wtau : Word} (hnn : nn = 2 ^ n0)
    (hx0 : 8 * nn ≤ 5 * bb) {t : Word} (h : InvW bb n0 nn wq wtau t) : Safe 4 t := by
  obtain ⟨_, _, hx⟩ := h
  have hnn0 : 0 < nn := by rw [hnn]; positivity
  have he := balE_pos t nn hnn0
  exact safe_of_bal t 4 nn (2 * nn - bb) hnn0 (by linarith) (by linarith)

private theorem InvW_Phi {bb mm : ℤ} (hmm : 2 ≤ mm) {n0 c0 : ℕ} {nn kk : ℤ} {wq wtau : Word}
    (hnn : nn = 2 ^ n0) (hbb : 1 ≤ bb) (hqw : paintw 4 wq = wq)
    (hqup : painta 4 wq * balE nn wq < (bb + 1) * mu 1 wq)
    (htau : wtau = bits bb.toNat) (hconv : ∀ a, c0 ≤ conv a wtau) (hc0 : 20 ≤ c0)
    (hkk : kk = 2 ^ c0) (hmk : 2 * mm + 8 ≤ kk * kk)
    (htb : 4 * balE 1 wtau ≤ balx 1 0 wtau + mm * balx 0 1 wtau) (htb1 : 0 ≤ balx 0 1 wtau)
    (htc : cntI wtau ≤ cntD wtau + 40)
    {t : Word} (h : InvW bb n0 nn wq wtau t) : InvW bb n0 nn wq wtau (Phi t) := by
  obtain ⟨⟨r, ht⟩, hcnt, hx⟩ := h
  have hnn0 : 0 < nn := by rw [hnn]; positivity
  obtain ⟨k, hk⟩ : ∃ k, k = cntD t - cntI t - n0 := ⟨_, rfl⟩
  have hp0 : (0 : ℤ) < 2 ^ k := by positivity
  have he1 : 0 < balE nn t := balE_pos t nn hnn0
  have hm1 : mu 1 t = 2 ^ k * balE nn t := by
    rw [mu_pow, balE_pow, hnn, one_mul, ← mul_assoc, ← pow_add, ← pow_add]
    congr 1
    omega
  have hlow := lower bb t 4 nn (2 * nn - bb) 1 hnn0 (by linarith)
  have hup : painta 4 t * balE nn t < (bb + 1) * mu 1 t := by
    rw [ht, List.append_assoc, painta_app, balE_app, mu_app]
    exact upper bb _ _ _ _ (balE_pos _ _ hnn0) hqup
  obtain ⟨hee, hamp⟩ := amplify bb t 4 nn (2 * nn - bb) 1 nn (2 * nn - bb) 1 hnn0 hnn0 le_rfl
    (by ring) (by linarith)
  have hcv : c0 ≤ conv 4 t := by
    rw [ht, List.append_assoc, conv_app, conv_app]
    have := hconv (painta (painta 4 wq) r)
    omega
  have hf1 : fc 1 4 t = 2 ^ conv 4 t := by rw [fc_pow, one_mul]
  have hk1 : 0 ≤ kk := by rw [hkk]; positivity
  have hkf : kk ≤ fc 1 4 t := by
    rw [hf1, hkk]; exact pow_le_pow_right₀ (by norm_num) hcv
  have he2 : 0 < balE nn (paintw 4 t) := balE_pos _ _ hnn0
  rw [hm1] at hlow hup hamp
  -- abbreviations
  generalize ha1 : painta 4 t = a1 at hlow hup hamp
  generalize he1' : balE nn t = e1 at hlow hup hamp hee hx he1
  generalize hx1 : balx nn (2 * nn - bb) t = x1 at hlow hamp hx
  generalize hf1' : fc 1 4 t = f1 at hamp hee hkf
  generalize he2' : balE nn (paintw 4 t) = e2 at hee he2
  generalize hy2' : balx nn (2 * nn - bb) (paintw 4 t) = y2 at hamp
  have hrr6 : 6 * e1 ≤ (a1 - bb * 2 ^ k) * e1 := by linarith
  have hr6 : 6 ≤ a1 - bb * 2 ^ k := le_of_mul_le_mul_right hrr6 he1
  have hrrp : (a1 - bb * 2 ^ k) * e1 < 2 ^ k * e1 := by linarith
  have hrp : a1 - bb * 2 ^ k < 2 ^ k := lt_of_mul_lt_mul_right hrrp he1.le
  generalize hrr : a1 - bb * 2 ^ k = rr at hr6 hrp
  have hf0 : 0 ≤ f1 := le_trans hk1 hkf
  have hy2 : ((mm + 4) * rr + mm) * e2 ≤ y2 := by
    have h1 : f1 * ((rr + 2) * e1) ≤ 2 * y2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hf0) hamp
      rw [← hrr]; linarith
    rw [hee] at h1
    have hq : 0 ≤ (rr + 2) * e2 := mul_nonneg (by omega) he2.le
    have hkk2 : kk * kk ≤ f1 * f1 := mul_le_mul hkf hkf hk1 hf0
    have H2 : (2 * mm + 8) * ((rr + 2) * e2) ≤ f1 * f1 * ((rr + 2) * e2) :=
      mul_le_mul_of_nonneg_right (le_trans hmk hkk2) hq
    have H3 : 0 ≤ mm * e2 := mul_nonneg (by omega) he2.le
    nlinarith
  have hphi : Phi t = paintw 4 t ++ (lowbits k rr.toNat ++ wtau) := by
    unfold Phi
    congr 1
    rw [htau]
    have hcast : (((bb.toNat * 2 ^ k + rr.toNat : ℕ)) : ℤ) = painta 4 t := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), ha1]
      linarith
    rw [← hcast, Int.toNat_natCast]
    refine bits_split k rr.toNat bb.toNat (by omega) ?_
    have : (rr.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg (by omega)]; exact hrp
    exact_mod_cast this
  refine ⟨⟨paintw (painta 4 wq) (r ++ wtau) ++ lowbits k rr.toNat, ?_⟩, ?_, ?_⟩
  · rw [hphi, ht, List.append_assoc, paintw_app, hqw]
    simp only [List.append_assoc]
  · rw [hphi, cntI_app, cntI_app, cntD_app, cntD_app]
    have := cntD_paintw t 4
    have := cntI_paintw t 4
    have := lowbits_cnt k rr.toNat
    omega
  · rw [hphi, balE_app, balx_app, balE_app, balx_app]
    apply tau_bal_gen mm wtau _ _ (balE_pos _ _ (balE_pos _ _ hnn0)) htb htb1
    apply lowbits_bal mm hmm k rr.toNat _ _ (balE_pos _ _ hnn0)
    · have : (rr.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]; exact hrp
      exact_mod_cast this
    · rw [Int.toNat_of_nonneg (by omega), he2', hy2']
      exact hy2

/-! ### The constants of the invariant -/

private def T0 : Word := [.o, .o]

private def wq : Word := (iterPhi 24 T0).take 1296

private def cbb : ℤ := (painta 4 wq - 2) / 2 ^ 80

private def wtau : Word := bits cbb.toNat

private def cnn : ℤ := 2 ^ 384

private def T25 : Word := iterPhi 25 T0

private def r25 : Word := (T25.drop 1296).take (T25.length - 1296 - 384)

private theorem c_small : allSafe 25 T0 = true := by decide +kernel

private theorem c_Hbb : 1 ≤ cbb := by decide +kernel

private theorem c_Hx0 : 8 * cnn ≤ 5 * cbb := by decide +kernel

private theorem c_Hqw : paintw 4 wq = wq := by decide +kernel

private theorem c_Hqup : painta 4 wq * balE cnn wq < (cbb + 1) * mu 1 wq := by decide +kernel

private theorem c_lb : 28 ≤ lb 0 0 wtau := by decide +kernel

private theorem c_Hconv (a : ℤ) : 28 ≤ conv a wtau :=
  le_trans c_lb (lb_sound wtau 0 0 a a (by simp))

private theorem c_Htb : 4 * balE 1 wtau ≤ balx 1 0 wtau + 2 ^ 44 * balx 0 1 wtau := by
  decide +kernel

private theorem c_Htb1 : 0 ≤ balx 0 1 wtau := by decide +kernel

private theorem c_Htc : cntI wtau ≤ cntD wtau + 40 := by decide +kernel

private theorem c_T25_split : T25 = wq ++ r25 ++ wtau := by decide +kernel

private theorem c_T25_cnt : cntI T25 + 384 ≤ cntD T25 := by decide +kernel

private theorem c_T25_bal : 4 * balE cnn T25 ≤ balx cnn (2 * cnn - cbb) T25 := by decide +kernel

private theorem InvW106_Phi {t : Word} (h : InvW cbb 384 cnn wq wtau t) :
    InvW cbb 384 cnn wq wtau (Phi t) :=
  InvW_Phi (mm := 2 ^ 44) (kk := 2 ^ 28) (by norm_num) rfl c_Hbb c_Hqw c_Hqup rfl c_Hconv
    (by norm_num) rfl (by norm_num) c_Htb c_Htb1 c_Htc h

private theorem InvW106_iter : ∀ (n : ℕ) (t : Word), InvW cbb 384 cnn wq wtau t →
    InvW cbb 384 cnn wq wtau (iterPhi n t)
  | 0, _, h => h
  | n + 1, _, h => InvW106_iter n _ (InvW106_Phi h)

private theorem good_T0 (n : ℕ) : Safe 4 (iterPhi n T0) := by
  rcases Nat.lt_or_ge n 25 with hn | hn
  · exact allSafe_sound 25 T0 c_small n hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [iterPhi_add]
    exact InvW_safe rfl c_Hx0
      (InvW106_iter m _ ⟨⟨r25, c_T25_split⟩, c_T25_cnt, c_T25_bal⟩)

/-! ## Visits on the machine -/

private abbrev Tp := ListBlank (Fin 2)

local infixr:67 " ∷ " => ListBlank.cons

/-- A visit: entering the half-tape `s` in state `B` on its first cell, the machine leaves it in
state `C` one cell to the left with `s` replaced by `s'`, never touching cells further left. -/
private def V (s s' : Tp) : Prop :=
  ∀ l : Tp, (l {{(1 : Fin 6)}}> s) [target_tm]⊢⁺ (l <{{(2 : Fin 6)}} s')

local macro "vnorm" : tactic => `(tactic| try simp only [ListBlank.head_cons,
  ListBlank.tail_cons, ListBlank.head_default_fin, ListBlank.tail_default,
  ListBlank.cons_zero_default, Turing.Tape.move, Turing.Tape.write])

local macro "vstep" : tactic => `(tactic| (refine ReachesStar.head (by rfl) ?_; vnorm))

local macro "vrun" : tactic => `(tactic| repeat (first | exact ReachesStar.refl _ _ | vstep))

private theorem V_app {s s' : Tp} (h : V s s') (L : Tp) {c : Cfg (Fin 2) (Fin 6)}
    (hc : (L <{{(2 : Fin 6)}} s') [target_tm]⊢* c) : (L {{(1 : Fin 6)}}> s) [target_tm]⊢* c :=
  (h L).to_star.trans hc

private theorem V_app_cons {a : Fin 2} {X s' : Tp} (h : V (a ∷ X) s') (L : Tp)
    {c : Cfg (Fin 2) (Fin 6)} (hc : (L <{{(2 : Fin 6)}} s') [target_tm]⊢* c) :
    ReachesStar target_tm ⟨some 1, ⟨a, L, X⟩⟩ c := by
  have h1 := (h L).to_star.trans hc
  simpa only [ListBlank.head_cons, ListBlank.tail_cons] using h1

private theorem v01 (s : Tp) : V (0 ∷ 1 ∷ s) (0 ∷ 0 ∷ s) := by
  intro l
  vnorm
  refine ReachesPlus.head (by rfl) ?_
  vnorm
  vrun

private theorem v000 (s : Tp) : V (0 ∷ 0 ∷ 0 ∷ s) (0 ∷ 1 ∷ 1 ∷ s) := by
  intro l
  vnorm
  refine ReachesPlus.head (by rfl) ?_
  vnorm
  vrun

private theorem v0010 {s s' : Tp} (h : V s s') :
    V (0 ∷ 0 ∷ 1 ∷ 0 ∷ s) (0 ∷ 1 ∷ 1 ∷ 0 ∷ s') := by
  intro l
  vnorm
  refine ReachesPlus.head (by rfl) ?_
  vnorm
  vrun
  refine V_app h _ ?_
  vnorm
  vrun

private theorem v1100 {s s1 s2 : Tp} (h1 : V s s1) (h2 : V s1 s2) :
    V (1 ∷ 1 ∷ 0 ∷ 0 ∷ s) (1 ∷ 1 ∷ 0 ∷ 0 ∷ s2) := by
  intro l
  vnorm
  refine ReachesPlus.head (by rfl) ?_
  vnorm
  vrun
  refine V_app h1 _ ?_
  vnorm
  vrun
  refine V_app h2 _ ?_
  vnorm
  vrun

private theorem v00110 {s s' : Tp} (h : V s s') :
    V (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ s) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ s') := by
  intro l
  vnorm
  refine ReachesPlus.head (by rfl) ?_
  vnorm
  vrun
  refine V_app h _ ?_
  vnorm
  vrun

private theorem v0011100 {s s' : Tp} (h : V s s') :
    V (0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ s) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ s') := by
  intro l
  vnorm
  refine ReachesPlus.head (by rfl) ?_
  vnorm
  vrun
  refine V_app h _ ?_
  vnorm
  vrun

private theorem v1101100 {s s1 s2 : Tp} (h1 : V s s1) (h2 : V (1 ∷ 1 ∷ 0 ∷ s1) s2) :
    V (1 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ s) (1 ∷ 1 ∷ 0 ∷ 0 ∷ s2) := by
  intro l
  vnorm
  refine ReachesPlus.head (by rfl) ?_
  vnorm
  vrun
  refine V_app h1 _ ?_
  vnorm
  repeat (first | (refine V_app_cons h2 _ ?_; vnorm) | vstep)
  vrun

private theorem V_o (x : Tp) : V (0 ∷ 1 ∷ 1 ∷ 0 ∷ x) (0 ∷ 0 ∷ 1 ∷ 0 ∷ x) := v01 _

private theorem V_i {x y : Tp} (h : V x y) :
    V (0 ∷ 0 ∷ 1 ∷ 0 ∷ x) (0 ∷ 1 ∷ 1 ∷ 0 ∷ y) := v0010 h

private theorem V_D {x y z : Tp} (h1 : V x y) (h2 : V y z) :
    V (1 ∷ 1 ∷ 0 ∷ 0 ∷ x) (1 ∷ 1 ∷ 0 ∷ 0 ∷ z) := v1100 h1 h2

private theorem V_blank : V default (0 ∷ 1 ∷ 1 ∷ 0 ∷ default) := by
  have h := v000 (default : Tp)
  simp only [ListBlank.cons_zero_default] at h ⊢
  exact h

/-! ## Rounds at the top level -/

private def top (u : Tp) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷ (default : Tp)) {{(1 : Fin 6)}}> u

private theorem init_top :
    (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* top (1 ∷ 1 ∷ default) := by
  unfold top
  change ReachesStar target_tm ⟨some 0, ⟨0, default, default⟩⟩ _
  vnorm
  vrun

private theorem round {u u' : Tp} (h : V u u') : (top u) [target_tm]⊢⁺ (top (0 ∷ u')) := by
  unfold top
  refine (h _).trans_star ?_
  vnorm
  vrun

private def Rnd (u u2 : Tp) : Prop := ∃ u1, V u u1 ∧ u2 = 0 ∷ u1

private theorem Rnd_top {u u2 : Tp} (h : Rnd u u2) : (top u) [target_tm]⊢⁺ (top u2) := by
  obtain ⟨u1, hv, rfl⟩ := h
  exact round hv

private theorem Rnd_P {u u2 : Tp} (h : Rnd u u2) :
    Rnd (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ u) (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ u2) := by
  obtain ⟨u1, hv, rfl⟩ := h
  exact ⟨_, v00110 hv, rfl⟩

private def Pj : ℕ → Tp → Tp
  | 0, u => u
  | j + 1, u => Pj j (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ u)

private theorem Rnd_Pj : ∀ (j : ℕ) {u u2 : Tp}, Rnd u u2 → Rnd (Pj j u) (Pj j u2)
  | 0, _, _, h => h
  | j + 1, _, _, h => Rnd_Pj j (Rnd_P h)

private def state (j : ℕ) (x : Tp) : Cfg (Fin 2) (Fin 6) :=
  top (Pj j (0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ x))

private theorem epoch (j : ℕ) {x s l : Tp} (h1 : V x s)
    (h2 : V (1 ∷ 1 ∷ 0 ∷ s) (1 ∷ 1 ∷ 0 ∷ 0 ∷ l)) :
    (state j x) [target_tm]⊢⁺ (state (j + 1) l) := by
  have R1 : Rnd (0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ x)
      (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ (1 ∷ 1 ∷ 0 ∷ s)) := ⟨_, v0011100 h1, rfl⟩
  have R2 : Rnd (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ (1 ∷ 1 ∷ 0 ∷ s))
      (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ l)) := Rnd_P ⟨_, h2, rfl⟩
  have R3 : Rnd (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ l))
      (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ (0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ l)) :=
    Rnd_P ⟨_, v01 (1 ∷ 0 ∷ 0 ∷ l), rfl⟩
  have R4 : Rnd (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ (0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ l))
      (0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ (0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ l)) :=
    Rnd_P ⟨_, v000 (1 ∷ 0 ∷ 0 ∷ l), rfl⟩
  exact ((Rnd_top (Rnd_Pj j R1)).trans (Rnd_top (Rnd_Pj j R2))).trans
    ((Rnd_top (Rnd_Pj j R3)).trans (Rnd_top (Rnd_Pj j R4)))

private theorem start :
    (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* state 0 (0 ∷ 0 ∷ 1 ∷ 0 ∷ default) := by
  have hD : ((1 : Fin 2) ∷ (1 : Fin 2) ∷ (default : Tp)) = 1 ∷ 1 ∷ 0 ∷ 0 ∷ default := by
    simp only [ListBlank.cons_zero_default]
  have R1 : Rnd (1 ∷ 1 ∷ 0 ∷ 0 ∷ default)
      (0 ∷ (1 ∷ 1 ∷ 0 ∷ 0 ∷ (0 ∷ 0 ∷ 1 ∷ 0 ∷ default))) :=
    ⟨_, V_D V_blank (V_o default), rfl⟩
  have R2 : Rnd (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ (0 ∷ 0 ∷ 1 ∷ 0 ∷ default))
      (0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ (0 ∷ 0 ∷ 1 ∷ 0 ∷ default)) :=
    ⟨_, v01 _, rfl⟩
  have R3 : Rnd (0 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ (0 ∷ 0 ∷ 1 ∷ 0 ∷ default))
      (0 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ (0 ∷ 0 ∷ 1 ∷ 0 ∷ default)) :=
    ⟨_, v000 _, rfl⟩
  have h0 := init_top
  rw [hD] at h0
  exact h0.trans ((Rnd_top R1).trans ((Rnd_top R2).trans (Rnd_top R3))).to_star

/-! ## Words representing half-tapes -/

private def Rep : Word → Tp → Prop
  | [], s => s = default
  | .D :: t, s => ∃ x y, s = 1 ∷ 1 ∷ 0 ∷ 0 ∷ x ∧ V x y ∧ Rep t y
  | .o :: t, s => ∃ x, s = 0 ∷ 1 ∷ 1 ∷ 0 ∷ x ∧ Rep t x
  | .i :: t, s => ∃ x, s = 0 ∷ 0 ∷ 1 ∷ 0 ∷ x ∧ Rep t x

private theorem Rep_D {t : Word} {s : Tp}
    (h : ∃ x y, s = 1 ∷ 1 ∷ 0 ∷ 0 ∷ x ∧ V x y ∧ Rep t y) : Rep (.D :: t) s := h

private theorem Rep_o {t : Word} {s : Tp} (h : ∃ x, s = 0 ∷ 1 ∷ 1 ∷ 0 ∷ x ∧ Rep t x) :
    Rep (.o :: t) s := h

private theorem Rep_i {t : Word} {s : Tp} (h : ∃ x, s = 0 ∷ 0 ∷ 1 ∷ 0 ∷ x ∧ Rep t x) :
    Rep (.i :: t) s := h

private def ex : Word → Tp
  | [] => default
  | .D :: t => 1 ∷ 1 ∷ 0 ∷ 0 ∷ ex t
  | .o :: t => 0 ∷ 1 ∷ 1 ∷ 0 ∷ ex t
  | .i :: t => 0 ∷ 0 ∷ 1 ∷ 0 ∷ ex t

private theorem Rep_lowbits : ∀ (k u : ℕ), Rep (lowbits k u) (ex (lowbits k u))
  | 0, _ => rfl
  | k + 1, u => by
    by_cases hev : u % 2 = 0
    · simp only [lowbits, hev, ↓reduceIte]
      exact Rep_o ⟨_, rfl, Rep_lowbits k (u / 2)⟩
    · simp only [lowbits, hev, ↓reduceIte]
      exact Rep_i ⟨_, rfl, Rep_lowbits k (u / 2)⟩

private def Vn : ℕ → Tp → Tp → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, V x z ∧ Vn n z y

private theorem Vn_succ {n : ℕ} {x z y : Tp} (h1 : V x z) (h2 : Vn n z y) : Vn (n + 1) x y :=
  ⟨z, h1, h2⟩

private theorem Vn_split : ∀ (n m : ℕ) (x z : Tp), Vn (n + m) x z →
    ∃ y, Vn n x y ∧ Vn m y z
  | 0, m, x, z, h => ⟨x, rfl, by simpa using h⟩
  | n + 1, m, x, z, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨x1, h1, h2⟩ := h
    obtain ⟨y, h3, h4⟩ := Vn_split n m x1 z h2
    exact ⟨y, Vn_succ h1 h3, h4⟩

private theorem Vn_D : ∀ (n : ℕ) (x y : Tp), Vn (n + n) x y →
    Vn n (1 ∷ 1 ∷ 0 ∷ 0 ∷ x) (1 ∷ 1 ∷ 0 ∷ 0 ∷ y)
  | 0, x, y, h => by
    have : x = y := h
    subst this
    exact rfl
  | n + 1, x, y, h => by
    rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega] at h
    obtain ⟨z1, h1, z2, h2, h3⟩ := h
    exact Vn_succ (V_D h1 h2) (Vn_D n z2 y h3)

private theorem Vn_o : ∀ (n : ℕ) (z z' : Tp), Vn n z z' →
    Vn (n + n) (0 ∷ 1 ∷ 1 ∷ 0 ∷ z) (0 ∷ 1 ∷ 1 ∷ 0 ∷ z') ∧
    Vn (n + n + 1) (0 ∷ 1 ∷ 1 ∷ 0 ∷ z) (0 ∷ 0 ∷ 1 ∷ 0 ∷ z')
  | 0, z, z', h => by
    have : z = z' := h
    subst this
    exact ⟨rfl, Vn_succ (V_o _) rfl⟩
  | n + 1, z, z', h => by
    obtain ⟨z1, h1, h2⟩ := h
    obtain ⟨A1, A2⟩ := Vn_o n z1 z' h2
    rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega]
    exact ⟨Vn_succ (V_o _) (Vn_succ (V_i h1) A1), Vn_succ (V_o _) (Vn_succ (V_i h1) A2)⟩

private theorem bits_three : bits 3 = [.i] := by decide +kernel

private theorem V_succ : ∀ p : ℕ, 1 ≤ p → V (ex (bits p)) (ex (bits (p + 1))) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
    · have hq : 1 ≤ q := by omega
      rw [bits_two_mul hq, bits_two_mul_add_one hq]
      exact V_o _
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [show 2 * 0 + 1 + 1 = 2 * 1 by rfl, bits_two_mul le_rfl,
          show 2 * 0 + 1 = 1 by rfl, bits_one]
        exact V_blank
      · rw [bits_two_mul_add_one hq, show 2 * q + 1 + 1 = 2 * (q + 1) by ring,
          bits_two_mul (by omega)]
        exact V_i (ih q (by omega) hq)

private theorem Vn_bits : ∀ (n p : ℕ), 1 ≤ p → Vn n (ex (bits p)) (ex (bits (p + n)))
  | 0, _, _ => rfl
  | n + 1, p, hp => by
    have h := Vn_bits n (p + 1) (by omega)
    rw [show p + 1 + n = p + (n + 1) by omega] at h
    exact Vn_succ (V_succ p hp) h

/-- If `t` represents `s` and the rewriting started at `a` is safe on `t`, the visits
`V (001 s)`, `V (110 s) = D l` exist and `V^(a-3) l` is represented by the rewritten word. -/
private theorem visit_lemma : ∀ (t : Word) (a : ℤ) (s : Tp) (n : ℕ),
    Rep t s → Safe a t → (n : ℤ) = a - 3 →
    ∃ h l w, V (0 ∷ 0 ∷ 1 ∷ s) (0 ∷ 1 ∷ 1 ∷ 0 ∷ h) ∧ V h l ∧
      V (1 ∷ 1 ∷ 0 ∷ s) (1 ∷ 1 ∷ 0 ∷ 0 ∷ l) ∧ Vn n l w ∧
      Rep (paintw a t ++ bits (painta a t).toNat) w
  | [], a, s, n, hR, hS, hn => by
    have hs : s = default := hR
    subst hs
    have ha : (3 : ℤ) ≤ a := hS
    refine ⟨0 ∷ 1 ∷ 1 ∷ 0 ∷ default, 0 ∷ 0 ∷ 1 ∷ 0 ∷ default,
      ex (bits a.toNat), ?_, V_o _, ?_, ?_, ?_⟩
    · have h := V_i V_blank
      simp only [ListBlank.cons_zero_default] at h ⊢
      exact h
    · have h := V_D V_blank (V_o default)
      simp only [ListBlank.cons_zero_default] at h ⊢
      exact h
    · have h := Vn_bits n 3 (by norm_num)
      rw [bits_three, show 3 + n = a.toNat by omega] at h
      exact h
    · change Rep (bits a.toNat) (ex (bits a.toNat))
      exact Rep_lowbits _ _
  | .D :: t, a, s, n, hR, hS, hn => by
    obtain ⟨x, y, rfl, hxy, hRy⟩ := hR
    obtain ⟨ha, hS'⟩ := hS
    obtain ⟨hy, ly, w, H1, H2, H3, H4, H5⟩ :=
      visit_lemma t (2 * a - 2) y (n + n + 1) hRy hS' (by omega)
    obtain ⟨w1, H4a, H4b⟩ := Vn_split (n + n) 1 ly w H4
    obtain ⟨w', H4c, rfl⟩ := H4b
    exact ⟨_, _, _, v0011100 hxy, H3, v1101100 hxy H3, Vn_D n _ _ H4a,
      Rep_D ⟨_, _, rfl, H4c, H5⟩⟩
  | .o :: t, a, s, n, hR, hS, hn => by
    obtain ⟨x, rfl, hRx⟩ := hR
    obtain ⟨ha, hS'⟩ := hS
    obtain ⟨hx, lx, w, H1, H2, H3, H4, H5⟩ :=
      visit_lemma t (2 * a) x (2 + (n + n + 1)) hRx hS' (by omega)
    obtain ⟨w2, H4a, H4'⟩ := Vn_split 2 (n + n + 1) lx w H4
    obtain ⟨w1, H4b, H4c⟩ := Vn_split (n + n) 1 w2 w H4'
    obtain ⟨z1, Ha1, z2, Ha2, rfl⟩ := H4a
    obtain ⟨w', H4d, rfl⟩ := H4c
    exact ⟨_, _, _, v0010 H3, V_D Ha1 Ha2, v1100 H3 (V_D Ha1 Ha2), Vn_D n _ _ H4b,
      Rep_D ⟨_, _, rfl, H4d, H5⟩⟩
  | .i :: t, a, s, n, hR, hS, hn => by
    obtain ⟨x, rfl, hRx⟩ := hR
    obtain ⟨ha, hS'⟩ := hS
    have hh := half_bounds a
    obtain ⟨hx, lx, w, H1, H2, H3, H4, H5⟩ :=
      visit_lemma t ((a - 1) / 2) x ((a - 1) / 2 - 3).toNat hRx hS' (by omega)
    have Hq : Vn (((a - 1) / 2 - 3).toNat + 1) hx w := Vn_succ H2 H4
    obtain ⟨Ho, Hi⟩ := Vn_o _ _ _ Hq
    have hw1 : V (0 ∷ 0 ∷ 1 ∷ (0 ∷ 0 ∷ 1 ∷ 0 ∷ x))
        (0 ∷ 1 ∷ 1 ∷ 0 ∷ (0 ∷ 0 ∷ 0 ∷ x)) := v0010 (v01 _)
    have hw3 : V (1 ∷ 1 ∷ 0 ∷ (0 ∷ 0 ∷ 1 ∷ 0 ∷ x))
        (1 ∷ 1 ∷ 0 ∷ 0 ∷ (0 ∷ 1 ∷ 1 ∷ x)) := v1100 (v01 _) (v000 x)
    by_cases hev : a % 2 = 0
    · refine ⟨0 ∷ 0 ∷ 0 ∷ x, 0 ∷ 1 ∷ 1 ∷ x, 0 ∷ 0 ∷ 1 ∷ 0 ∷ w, hw1, v000 x, hw3,
        ?_, ?_⟩
      · rw [show n = (((a - 1) / 2 - 3).toNat + 1) + (((a - 1) / 2 - 3).toNat + 1) + 1 + 1 + 1
          by omega]
        exact Vn_succ (v01 (1 ∷ x)) (Vn_succ H1 Hi)
      · change Rep ((if a % 2 = 0 then Letter.i else Letter.o) ::
          (paintw ((a - 1) / 2) t ++ bits (painta ((a - 1) / 2) t).toNat)) _
        simp only [hev, ↓reduceIte]
        exact Rep_i ⟨_, rfl, H5⟩
    · refine ⟨0 ∷ 0 ∷ 0 ∷ x, 0 ∷ 1 ∷ 1 ∷ x, 0 ∷ 1 ∷ 1 ∷ 0 ∷ w, hw1, v000 x, hw3,
        ?_, ?_⟩
      · rw [show n = (((a - 1) / 2 - 3).toNat + 1) + (((a - 1) / 2 - 3).toNat + 1) + 1 + 1
          by omega]
        exact Vn_succ (v01 (1 ∷ x)) (Vn_succ H1 Ho)
      · change Rep ((if a % 2 = 0 then Letter.i else Letter.o) ::
          (paintw ((a - 1) / 2) t ++ bits (painta ((a - 1) / 2) t).toNat)) _
        simp only [hev, ↓reduceIte]
        exact Rep_o ⟨_, rfl, H5⟩

/-! ## The invariant and non-halting -/

private def Good (t : Word) : Prop := ∀ n, Safe 4 (iterPhi n t)

private def Inv (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ j x s t, c = state j x ∧ V x s ∧ Rep t s ∧ Good t

private theorem Inv_step (c : Cfg (Fin 2) (Fin 6)) (hc : Inv c) :
    ∃ c', (c [target_tm]⊢⁺ c') ∧ Inv c' := by
  obtain ⟨j, x, s, t, rfl, hxs, hR, hG⟩ := hc
  obtain ⟨h, l, w, _, _, H3, H4, H5⟩ := visit_lemma t 4 s 1 hR (hG 0) (by norm_num)
  obtain ⟨w', H4', rfl⟩ := H4
  exact ⟨state (j + 1) l, epoch j hxs H3, j + 1, l, _, Phi t, rfl, H4', H5,
    fun n => hG (n + 1)⟩

private theorem is_does_not_halt : IsNotHalt target_tm := by
  refine IsNotHalt.of_reachesPlus_invariant (P := Inv) start ?_ Inv_step
  exact ⟨0, _, _, T0, rfl, V_i V_blank, Rep_o ⟨_, rfl, Rep_o ⟨_, rfl, rfl⟩⟩, good_T0⟩

public section

/-- The machine `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` does not halt from the blank tape. -/
theorem is_not_halt : IsNotHalt target := by
  rw [target_eq_target_tm]
  exact is_does_not_halt

end

end BusyBeaver.M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_1RB0RE
