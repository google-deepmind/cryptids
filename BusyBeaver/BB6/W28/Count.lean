module

public import BusyBeaver.BB6.W28.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BusyBeaver.BB6.W28

def runs (x : ℤ) : ℤ := ones (Int.ldiff x (2 * x))

def zsum (f : ℕ → ℤ) (n : ℕ) : ℤ := ((List.range n).map f).sum

def Gv (s : ℤ) (n : ℕ) : ℤ := Zs s 0 + zsum (Gstar s) n

def Wv (s : ℤ) (n i : ℕ) : ℤ := Zs s i + zsum (Gstar s) n - zsum (Gstar s) i

def Fc (s : ℤ) (n : ℕ) (t : ℤ) : ℤ := piT (t + s) (Gv s n)

def Bn (n : ℕ) : ℤ := 10 ^ 8 * pow2 (max 0 ((n : ℤ) - 100))

def reaches (i : ℕ) (t : ℤ) : Prop := ∀ b, posB i = some b → t ≤ b

def posTerms (sg : Bool) (p : ℕ) (k : ℤ) : List Term :=
  if p = 0 then []
  else if p % 2 = 0 then posTerms sg (p / 2) (k + 1)
  else (sg, k) :: posTerms sg (p / 2) (k + 1)

def binTerms (sg : Bool) (a : ℤ) : List Term := posTerms sg a.natAbs 0

def shiftTerms (k : ℤ) (l : List Term) : List Term := l.map fun t ↦ (t.1, t.2 + k)

def vTerms (base c : ℤ) : List Segment → List Term
  | [] => []
  | s :: t =>
    let P := base + 3 * segLen (s :: t) / 2
    (false, P + segK s + 2) ::
      (if c = 3 then [(true, P), (true, P + 1)] else [(true, P)]) ++ vTerms base 1 t

def plusTerms (z z' : ReadingStart) : List Term :=
  match z.h with
  | .blank =>
    if z'.aux then (true, rdD z - 1) :: (if rdE z % 2 = 0 then [(false, z'.p)] else [])
    else [(true, rdD z + 1)]
  | _ => [(true, rdD z + 1)]

def minusTerms (z : ReadingStart) : List Term :=
  match z.h with
  | .S => [(false, rdL z + 2), (false, rdL z + 3)]
  | .H => [(false, rdL z + 2)]
  | .blank => []

def headTerms (s : ℤ) (i : ℕ) : List Term :=
  if (rd i).aux then []
  else
    let P := bpos i - 1 + 3 * rdQ (rd i) / 2
    (true, s + P) :: (true, s + P + 1) :: (false, s + P + Kz i + 2) :: []

def highTerms (s : ℤ) (i : ℕ) : List Term :=
  shiftTerms (s + cpos (i + 1)) (plusTerms (rd i) (rd (i + 1)) ++ minusTerms (rd i))
    ++ headTerms s i

def lowTerms (s : ℤ) (i : ℕ) : List Term :=
  binTerms false (Zs s i % pow2 (s + bpos i)) ++
    shiftTerms (s + cpos (i + 1)) (binTerms (decide (0 ≤ dlt i)) (dlt i))

def vtermsAt (s : ℤ) (i : ℕ) : List Term :=
  vTerms (s + bpos i - 1) (vc (rd i)) (vsegs (rd i))

def stepTerms (s : ℤ) (i : ℕ) : List Term := lowTerms s i ++ vtermsAt s i

def GTerms (s : ℤ) (n : ℕ) (l0 : List Term) : List Term :=
  shiftTerms s l0 ++ (List.range n).flatMap (highTerms s)

def WTerms (s : ℤ) (n i : ℕ) (l0 : List Term) : List Term :=
  GTerms s n l0 ++ (List.range i).flatMap (stepTerms s)

def x0Rep (l0 : List Term) : Prop :=
  l0.length ≤ 1000 ∧ (∀ t ∈ l0, 0 ≤ t.2 ∧ t.2 ≤ L0) ∧ termsSum l0 = stX (rd 0)

private theorem countPow2Eq {n : ℤ} (h : 0 ≤ n) : pow2 n = 2 ^ n.toNat := ite_eq_left h

private theorem countPow2Neg {n : ℤ} (h : n < 0) : pow2 n = 0 := ite_eq_right (by omega)

private theorem countPow2Pos {n : ℤ} (h : 0 ≤ n) : 0 < pow2 n := by
  rw [countPow2Eq h]
  exact pow_pos (by norm_num) _

private theorem countPow2Nonneg (n : ℤ) : 0 ≤ pow2 n := by
  rcases le_or_gt 0 n with h | h
  · exact (countPow2Pos h).le
  · exact (countPow2Neg h).ge

private theorem countPow2Nat (n : ℕ) : pow2 n = 2 ^ n := by
  rw [countPow2Eq (Int.natCast_nonneg n), Int.toNat_natCast]

private theorem countPow2Add {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pow2 (a + b) = pow2 a * pow2 b := by
  rw [countPow2Eq ha, countPow2Eq hb, countPow2Eq (by omega), Int.toNat_add ha hb, pow_add]

private theorem countPow2Mono {a b : ℤ} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  rcases le_or_gt 0 a with ha | ha
  · rw [countPow2Eq ha, countPow2Eq (by omega)]
    exact pow_le_pow_right₀ (by norm_num) (Int.toNat_le_toNat h)
  · rw [countPow2Neg ha]
    exact countPow2Nonneg b

private theorem countPow2Dvd {a b : ℤ} (ha : 0 ≤ a) (h : a ≤ b) : pow2 a ∣ pow2 b := by
  have e : pow2 b = pow2 a * pow2 (b - a) := by
    rw [← countPow2Add ha (by omega)]
    congr 1
    ring
  rw [e]
  exact dvd_mul_right _ _

private theorem countPow2One : pow2 1 = 2 := rfl

private theorem countPow2Succ {a : ℤ} (h : 0 ≤ a) : pow2 (a + 1) = 2 * pow2 a := by
  rw [countPow2Add h (by omega), countPow2One, mul_comm]

private theorem countLtPow {B : ℤ} (h : 0 ≤ B) : B < pow2 B := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [countPow2Nat]
  exact_mod_cast Nat.lt_two_pow_self

private theorem countDigitsBit (n g : ℕ) (hg : g < 2) :
    (Nat.digits 2 (2 * n + g)).sum = (Nat.digits 2 n).sum + g := by
  by_cases h : g ≠ 0 ∨ n ≠ 0
  · rw [add_comm (2 * n), Nat.digits_add 2 one_lt_two g n hg h, List.sum_cons, add_comm]
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 0 := by omega
    simp

private theorem countDigitsCarry (N : ℕ) : ∀ a b c : ℕ, a + b = N → c ≤ 1 →
    (Nat.digits 2 (a + b + c)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum + c := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b c hN hc
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> simp
    · have ha := countDigitsBit (a / 2) (a % 2) (Nat.mod_lt _ two_pos)
      have hb := countDigitsBit (b / 2) (b % 2) (Nat.mod_lt _ two_pos)
      rw [Nat.div_add_mod] at ha hb
      have hs := countDigitsBit (a / 2 + b / 2 + (a % 2 + b % 2 + c) / 2)
        ((a % 2 + b % 2 + c) % 2) (Nat.mod_lt _ two_pos)
      have e : 2 * (a / 2 + b / 2 + (a % 2 + b % 2 + c) / 2) + (a % 2 + b % 2 + c) % 2
          = a + b + c := by omega
      rw [e] at hs
      have hi := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) ((a % 2 + b % 2 + c) / 2)
        rfl (by omega)
      omega

private theorem countOnesNonneg (a : ℤ) : 0 ≤ ones a := Int.natCast_nonneg _

private theorem countOnesZero : ones 0 = 0 := by simp [ones]

private theorem countOnesBit {m g : ℤ} (hm : 0 ≤ m) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    ones (2 * m + g) = ones m + g := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hg
  have e : (2 * (n : ℤ) + (k : ℤ)).toNat = 2 * n + k := by omega
  unfold ones
  rw [e, Int.toNat_natCast, countDigitsBit n k (by omega)]
  exact Int.natCast_add _ _

private theorem countOnesTwoMul (a : ℤ) : ones (2 * a) = ones a := by
  rcases le_or_gt 0 a with h | h
  · simpa using countOnesBit h (g := 0) le_rfl zero_le_one
  · unfold ones
    rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonpos (by omega)]

private theorem countOnesOdd {a : ℤ} (h : 0 ≤ a) : ones (2 * a + 1) = ones a + 1 :=
  countOnesBit h zero_le_one le_rfl

private theorem countOnesOne : ones 1 = 1 := by
  simpa [countOnesZero] using countOnesOdd le_rfl

private theorem countOnesLe {a : ℤ} (h : 0 ≤ a) : ones a ≤ a := by
  have h1 : ones a ≤ (a.toNat : ℤ) := by
    unfold ones
    exact_mod_cast Nat.digit_sum_le 2 a.toNat
  omega

private theorem countOnesAdd {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ones (a + b) ≤ ones a + ones b := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have h := countDigitsCarry (n + m) n m 0 rfl zero_le_one
  unfold ones
  rw [← Int.natCast_add, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  exact_mod_cast h

private theorem countOnesConcat (g : ℕ) : ∀ c a : ℤ, 0 ≤ c → c < 2 ^ g → 0 ≤ a →
    ones (c + 2 ^ g * a) = ones c + ones a := by
  induction g with
  | zero =>
    intro c a hc hc' _
    have h0 : c = 0 := by
      rw [pow_zero] at hc'
      omega
    simp [h0, countOnesZero]
  | succ g ih =>
    intro c a hc hc' ha
    rw [pow_succ'] at hc' ⊢
    have h1 : 0 ≤ c / 2 := by omega
    have h2 : c / 2 < 2 ^ g := by omega
    have h3 : 0 ≤ c / 2 + 2 ^ g * a := add_nonneg h1 (mul_nonneg (by positivity) ha)
    have e : c + 2 * 2 ^ g * a = 2 * (c / 2 + 2 ^ g * a) + c % 2 := by
      have := Int.mul_ediv_add_emod c 2
      linear_combination -this
    have ec : ones c = ones (c / 2) + c % 2 := by
      conv_lhs => rw [← Int.mul_ediv_add_emod c 2]
      exact countOnesBit h1 (by omega) (by omega)
    rw [e, countOnesBit h3 (by omega) (by omega), ih _ _ h1 h2 ha, ec]
    ring

private theorem countOnesConcat' {g c a : ℤ} (hg : 0 ≤ g) (hc : 0 ≤ c) (hc' : c < pow2 g)
    (ha : 0 ≤ a) : ones (c + pow2 g * a) = ones c + ones a := by
  rw [countPow2Eq hg] at hc' ⊢
  exact countOnesConcat _ c a hc hc' ha

private theorem countOnesMod {x t : ℤ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ones x = ones (x % pow2 t) + ones (x / pow2 t) := by
  have hp := countPow2Pos ht
  rw [← countOnesConcat' ht (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
    (Int.ediv_nonneg hx hp.le), Int.emod_add_mul_ediv]

private theorem countOnesPow2Mul {k a : ℤ} (hk : 0 ≤ k) (ha : 0 ≤ a) :
    ones (pow2 k * a) = ones a := by
  have h := countOnesConcat' hk le_rfl (countPow2Pos hk) ha
  simpa [countOnesZero] using h

private theorem countOnesLtNat (g : ℕ) : ∀ x : ℤ, 0 ≤ x → x < 2 ^ g → ones x ≤ g := by
  induction g with
  | zero =>
    intro x hx hx'
    have h0 : x = 0 := by
      rw [pow_zero] at hx'
      omega
    simp [h0, countOnesZero]
  | succ g ih =>
    intro x hx hx'
    rw [pow_succ'] at hx'
    have h1 : 0 ≤ x / 2 := by omega
    have h2 : x / 2 < 2 ^ g := by omega
    have ex : ones x = ones (x / 2) + x % 2 := by
      conv_lhs => rw [← Int.mul_ediv_add_emod x 2]
      exact countOnesBit h1 (by omega) (by omega)
    have := ih _ h1 h2
    push_cast
    omega

private theorem countOnesLt {g x : ℤ} (hg : 0 ≤ g) (hx : 0 ≤ x) (hx' : x < pow2 g) :
    ones x ≤ g := by
  rw [countPow2Eq hg] at hx'
  have := countOnesLtNat _ x hx hx'
  omega

private theorem countOnesFullNat (g : ℕ) : ones (2 ^ g - 1) = g := by
  induction g with
  | zero => simp [countOnesZero]
  | succ g ih =>
    have hp : (0 : ℤ) < 2 ^ g := by positivity
    have e : (2 : ℤ) ^ (g + 1) - 1 = 2 * (2 ^ g - 1) + 1 := by
      rw [pow_succ']
      ring
    rw [e, countOnesOdd (by omega), ih]
    push_cast
    ring

private theorem countOnesFull {g : ℤ} (hg : 0 ≤ g) : ones (pow2 g - 1) = g := by
  rw [countPow2Eq hg, countOnesFullNat]
  omega

private theorem countPiNonneg (t W : ℤ) : 0 ≤ piT t W := by
  unfold piT
  split
  · exact le_rfl
  · exact countOnesNonneg _

private theorem countPiLow {t : ℤ} (W : ℤ) (h : t ≤ 0) : piT t W = 0 := ite_eq_left h

private theorem countPiEq {t : ℤ} (W : ℤ) (h : 0 ≤ t) : piT t W = ones (W % pow2 t) := by
  unfold piT
  split
  · have h0 : t = 0 := by omega
    rw [h0, show pow2 0 = 1 from rfl, Int.emod_one, countOnesZero]
  · rfl

theorem countPiAdd (t A B : ℤ) : piT t (A + B) ≤ piT t A + piT t B := by
  rcases le_or_gt t 0 with h | h
  · rw [countPiLow _ h, countPiLow _ h, countPiLow _ h]
    omega
  · have h0 : 0 ≤ t := h.le
    have hp := countPow2Pos h0
    rw [countPiEq _ h0, countPiEq _ h0, countPiEq _ h0, Int.add_emod]
    have hA := Int.emod_nonneg A hp.ne'
    have hB := Int.emod_nonneg B hp.ne'
    have h1 := countOnesMod (add_nonneg hA hB) h0
    have h2 := countOnesAdd hA hB
    have h3 := countOnesNonneg ((A % pow2 t + B % pow2 t) / pow2 t)
    omega

private theorem countModMul (x : ℤ) {a b : ℤ} (ha : 0 < a) :
    x % (a * b) = x % a + a * (x / a % b) := by
  rw [Int.emod_def x (a * b), Int.emod_def x a, Int.emod_def (x / a) b,
    ← Int.ediv_ediv_of_nonneg ha.le]
  ring

private theorem countPiSplit {v h : ℤ} (W : ℤ) (hv : 0 ≤ v) (hh : 0 ≤ h) :
    piT (v + h) W = piT v W + piT h (W / pow2 v) := by
  have pv := countPow2Pos hv
  have ph := countPow2Pos hh
  rw [countPiEq _ (by omega), countPiEq _ hv, countPiEq _ hh, countPow2Add hv hh,
    countModMul W pv]
  exact countOnesConcat' hv (Int.emod_nonneg _ pv.ne') (Int.emod_lt_of_pos _ pv)
    (Int.emod_nonneg _ ph.ne')

private theorem countPiMono {t u : ℤ} (W : ℤ) (h : t ≤ u) : piT t W ≤ piT u W := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [countPiLow _ h0]
    exact countPiNonneg _ _
  · have e : u = t + (u - t) := by ring
    have h2 := countPiSplit W h0.le (show 0 ≤ u - t by omega)
    rw [← e] at h2
    have := countPiNonneg (u - t) (W / pow2 t)
    omega

private theorem countPiOnes (t : ℤ) {W : ℤ} (hW : 0 ≤ W) : piT t W ≤ ones W := by
  rcases le_or_gt t 0 with h | h
  · rw [countPiLow _ h]
    exact countOnesNonneg _
  · rw [countPiEq _ h.le]
    have h1 := countOnesMod hW h.le
    have := countOnesNonneg (W / pow2 t)
    omega

private theorem countPiLe {t : ℤ} (W : ℤ) (h : 0 ≤ t) : piT t W ≤ t := by
  have hp := countPow2Pos h
  rw [countPiEq _ h]
  exact countOnesLt h (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)

private theorem countPiPeriodic {t : ℤ} (A : ℤ) {H : ℤ} (h : pow2 t ∣ H) :
    piT t (A + H) = piT t A := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [countPiLow _ h0, countPiLow _ h0]
  · obtain ⟨k, rfl⟩ := h
    rw [countPiEq _ h0.le, countPiEq _ h0.le, Int.add_mul_emod_self_left]

private theorem countPiShift (t : ℤ) {k : ℤ} (W : ℤ) (hk : 0 ≤ k) :
    piT t (pow2 k * W) = piT (t - k) W := by
  have pk := countPow2Pos hk
  have e0 : piT k (pow2 k * W) = 0 := by
    rw [countPiEq _ hk, Int.mul_emod_right, countOnesZero]
  rcases le_or_gt t k with h | h
  · rw [countPiLow W (show t - k ≤ 0 by omega)]
    have h1 := countPiMono (pow2 k * W) h
    have h2 := countPiNonneg t (pow2 k * W)
    omega
  · have e : t = k + (t - k) := by ring
    have h2 := countPiSplit (pow2 k * W) hk (show 0 ≤ t - k by omega)
    rw [← e, e0, zero_add, Int.mul_ediv_cancel_left _ pk.ne'] at h2
    exact h2

private theorem countPiMod {t m : ℤ} (W : ℤ) (htm : t ≤ m) :
    piT t (W % pow2 m) = piT t W := by
  rcases le_or_gt t 0 with h | h
  · rw [countPiLow _ h, countPiLow _ h]
  · have hd : pow2 t ∣ pow2 m * (W / pow2 m) := (countPow2Dvd h.le htm).mul_right _
    conv_rhs => rw [← Int.emod_add_mul_ediv W (pow2 m)]
    exact (countPiPeriodic _ hd).symm

private theorem countPiNegOne {h : ℤ} (hh : 0 ≤ h) : piT h (-1) = h := by
  have hp := countPow2Pos hh
  have e : (-1 : ℤ) % pow2 h = pow2 h - 1 := by
    have e1 : (-1 : ℤ) = (pow2 h - 1) + pow2 h * (-1) := by ring
    conv_lhs => rw [e1]
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [countPiEq _ hh, e, countOnesFull hh]

private theorem countRunsNonneg (x : ℤ) : 0 ≤ runs x := countOnesNonneg _

private theorem countLdiffNonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ Int.ldiff a b := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  exact Int.natCast_nonneg (Nat.ldiff n m)

private theorem countLdiffBit (p q : Bool) (a b : ℤ) :
    Int.ldiff (2 * a + cond p 1 0) (2 * b + cond q 1 0)
      = 2 * Int.ldiff a b + cond (p && !q) 1 0 := by
  have h := Int.ldiff_bit p a q b
  rwa [Int.bit_val, Int.bit_val, Int.bit_val] at h

private theorem countRunsZero : runs 0 = 0 := by
  have h := countLdiffBit false false 0 0
  simp only [Bool.cond_false, add_zero, mul_zero, Bool.not_false, Bool.and_true] at h
  have e : Int.ldiff 0 0 = 0 := by omega
  unfold runs
  rw [mul_zero, e, countOnesZero]

private theorem countRunsEven (a : ℤ) : runs (2 * a) = runs a := by
  have h := countLdiffBit false false a (2 * a)
  simp only [Bool.cond_false, add_zero, Bool.not_false, Bool.and_true] at h
  unfold runs
  rw [h, countOnesTwoMul]

private theorem countQEven (b : ℤ) : ones (Int.ldiff (2 * b) (2 * (2 * b) + 1)) = runs b := by
  have h := countLdiffBit false true b (2 * b)
  simp only [Bool.cond_false, Bool.cond_true, add_zero, Bool.false_and] at h
  unfold runs
  rw [h, countOnesTwoMul]

private theorem countQOdd (b : ℤ) :
    ones (Int.ldiff (2 * b + 1) (2 * (2 * b + 1) + 1)) = ones (Int.ldiff b (2 * b + 1)) := by
  have h := countLdiffBit true true b (2 * b + 1)
  simp only [Bool.cond_false, Bool.cond_true, add_zero, Bool.not_true, Bool.and_false] at h
  rw [h, countOnesTwoMul]

private theorem countRunsOddQ {b : ℤ} (hb : 0 ≤ b) :
    runs (2 * b + 1) = ones (Int.ldiff b (2 * b + 1)) + 1 := by
  have h := countLdiffBit true false b (2 * b + 1)
  simp only [Bool.cond_false, Bool.cond_true, add_zero, Bool.not_false, Bool.and_true] at h
  unfold runs
  rw [h, countOnesOdd (countLdiffNonneg hb (by omega))]

private theorem countBinInd (P : ℤ → Prop) (h0 : P 0)
    (he : ∀ a, 0 ≤ a → P a → P (2 * a)) (ho : ∀ a, 0 ≤ a → P a → P (2 * a + 1)) :
    ∀ a, 0 ≤ a → P a := by
  intro a ha
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    · have h := ih (n / 2) (by omega) (Int.natCast_nonneg _)
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have e : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
        rw [e]
        exact he _ (Int.natCast_nonneg _) h
      · have e : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by omega
        rw [e]
        exact ho _ (Int.natCast_nonneg _) h

private theorem countQRuns : ∀ a : ℤ, 0 ≤ a →
    ones (Int.ldiff a (2 * a + 1)) = runs a - (if a % 2 = 0 then 0 else 1) := by
  refine countBinInd _ ?_ ?_ ?_
  · have h := countQEven 0
    rw [mul_zero] at h
    rw [h, ite_eq_left (by omega : (0 : ℤ) % 2 = 0), sub_zero]
  · intro b _ _
    have e : 2 * b % 2 = 0 := by omega
    rw [countQEven, countRunsEven, ite_eq_left e, sub_zero]
  · intro b hb _
    have e : ¬(2 * b + 1) % 2 = 0 := by omega
    rw [countQOdd, ite_eq_right e, countRunsOddQ hb]
    ring

private theorem countRunsOdd {a : ℤ} (ha : 0 ≤ a) :
    runs (2 * a + 1) = runs a + (if a % 2 = 0 then 1 else 0) := by
  rw [countRunsOddQ ha, countQRuns a ha]
  split_ifs <;> ring

private theorem countRunsAddOne : ∀ a : ℤ, 0 ≤ a →
    runs (a + 1) ≤ runs a + (if a % 2 = 0 then 1 else 0) := by
  refine countBinInd _ ?_ ?_ ?_
  · have h := countRunsOdd (a := 0) le_rfl
    rw [mul_zero] at h
    rw [h]
  · intro b hb _
    have e : 2 * b % 2 = 0 := by omega
    rw [ite_eq_left e, countRunsOdd hb, countRunsEven]
    split_ifs <;> omega
  · intro b hb ih
    have e : ¬(2 * b + 1) % 2 = 0 := by omega
    have e2 : 2 * b + 1 + 1 = 2 * (b + 1) := by ring
    rw [ite_eq_right e, e2, countRunsEven, countRunsOdd hb, add_zero]
    exact ih

private theorem countRunsSubOne : ∀ a : ℤ, 0 ≤ a → 1 ≤ a →
    runs (a - 1) ≤ runs a + (if a % 2 = 0 then 1 else 0) := by
  refine countBinInd _ ?_ ?_ ?_
  · intro h
    omega
  · intro b hb ih h
    have e : 2 * b % 2 = 0 := by omega
    have e2 : 2 * b - 1 = 2 * (b - 1) + 1 := by ring
    rw [ite_eq_left e, e2, countRunsOdd (by omega), countRunsEven]
    have h6 := ih (by omega)
    split_ifs at h6 ⊢ <;> omega
  · intro b hb _ _
    have e : ¬(2 * b + 1) % 2 = 0 := by omega
    have e2 : 2 * b + 1 - 1 = 2 * b := by ring
    rw [ite_eq_right e, e2, countRunsEven, countRunsOdd hb, add_zero]
    split_ifs <;> omega

private theorem countRunsPow (k : ℕ) : ∀ a : ℤ, 0 ≤ a →
    runs (a + 2 ^ k) ≤ runs a + 1 ∧ (2 ^ k ≤ a → runs (a - 2 ^ k) ≤ runs a + 1) := by
  induction k with
  | zero =>
    intro a ha
    rw [pow_zero]
    constructor
    · have := countRunsAddOne a ha
      split_ifs at this <;> omega
    · intro h
      have := countRunsSubOne a ha h
      split_ifs at this <;> omega
  | succ k ih =>
    intro a ha
    have pk : (0 : ℤ) < 2 ^ k := by positivity
    have ev : 0 < k → (2 : ℤ) ^ k % 2 = 0 := fun h ↦
      Int.emod_eq_zero_of_dvd (dvd_pow_self (2 : ℤ) h.ne')
    rw [pow_succ']
    obtain ⟨b, hb, rfl | rfl⟩ : ∃ b : ℤ, 0 ≤ b ∧ (a = 2 * b ∨ a = 2 * b + 1) :=
      ⟨a / 2, by omega, by omega⟩
    · obtain ⟨iha, ihs⟩ := ih b hb
      constructor
      · have e : 2 * b + 2 * 2 ^ k = 2 * (b + 2 ^ k) := by ring
        rw [e, countRunsEven, countRunsEven]
        exact iha
      · intro h
        have e : 2 * b - 2 * 2 ^ k = 2 * (b - 2 ^ k) := by ring
        rw [e, countRunsEven, countRunsEven]
        exact ihs (by omega)
    · obtain ⟨iha, ihs⟩ := ih b hb
      constructor
      · have e : 2 * b + 1 + 2 * 2 ^ k = 2 * (b + 2 ^ k) + 1 := by ring
        rw [e, countRunsOdd (by omega), countRunsOdd hb]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [pow_zero]
          have := countRunsAddOne b hb
          split_ifs at this ⊢ <;> omega
        · have e2 : (b + 2 ^ k) % 2 = 0 ↔ b % 2 = 0 := by
            have := ev hk
            omega
          simp only [e2]
          split_ifs <;> omega
      · intro h
        have hle : 2 ^ k ≤ b := by omega
        have e : 2 * b + 1 - 2 * 2 ^ k = 2 * (b - 2 ^ k) + 1 := by ring
        rw [e, countRunsOdd (by omega), countRunsOdd hb]
        have ihs' := ihs hle
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [pow_zero] at hle ⊢
          have := countRunsSubOne b hb hle
          split_ifs at this ⊢ <;> omega
        · have e2 : (b - 2 ^ k) % 2 = 0 ↔ b % 2 = 0 := by
            have := ev hk
            omega
          simp only [e2]
          split_ifs <;> omega

theorem countRunsStep (a k : ℤ) :
    0 ≤ a → 0 ≤ k →
      runs (a + pow2 k) ≤ runs a + 1 ∧ (pow2 k ≤ a → runs (a - pow2 k) ≤ runs a + 1) := by
  intro ha hk
  rw [countPow2Eq hk]
  exact countRunsPow _ a ha

private theorem countSumCons (t : Term) (l : List Term) :
    termsSum (t :: l) = termVal t + termsSum l := rfl

private theorem countSumNil : termsSum [] = 0 := rfl

private theorem countSumAppend (l m : List Term) :
    termsSum (l ++ m) = termsSum l + termsSum m := by
  induction l with
  | nil => rw [List.nil_append, countSumNil, zero_add]
  | cons t l ih => rw [List.cons_append, countSumCons, countSumCons, ih, add_assoc]

private theorem countSumPerm {l m : List Term} (h : l.Perm m) : termsSum l = termsSum m := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [countSumCons, countSumCons, ih]
  | swap x y l => simp only [countSumCons]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem countSumFilter (f : Term → Bool) (l : List Term) :
    termsSum l = termsSum (l.filter f) + termsSum (l.filter fun t ↦ !f t) := by
  rw [← countSumAppend]
  exact (countSumPerm (List.filter_append_perm f l)).symm

private theorem countLenFilter (f : Term → Bool) (l : List Term) :
    (l.filter f).length + (l.filter fun t ↦ !f t).length = l.length := by
  rw [← List.length_append]
  exact (List.filter_append_perm f l).length_eq

private theorem countValTrue (e : ℤ) : termVal (true, e) = pow2 e := rfl

private theorem countValFalse (e : ℤ) : termVal (false, e) = -pow2 e := rfl

private theorem countRunsAdds (l : List Term) (a : ℤ) (h : ∀ t ∈ l, t.1 = true ∧ 0 ≤ t.2)
    (ha : 0 ≤ a) : 0 ≤ a + termsSum l ∧ runs (a + termsSum l) ≤ runs a + l.length := by
  induction l with
  | nil => simpa [countSumNil] using ha
  | cons t l ih =>
    obtain ⟨sg, e⟩ := t
    have hs : sg = true := (h _ List.mem_cons_self).1
    have he : 0 ≤ e := (h _ List.mem_cons_self).2
    obtain ⟨ih1, ih2⟩ := ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    subst hs
    have pe := countPow2Pos he
    have e1 : a + termsSum ((true, e) :: l) = a + termsSum l + pow2 e := by
      rw [countSumCons, countValTrue]
      ring
    rw [e1, List.length_cons]
    have := (countRunsStep _ e ih1 he).1
    push_cast
    exact ⟨by omega, by omega⟩

private theorem countSumNonpos (l : List Term) (h : ∀ t ∈ l, t.1 = false ∧ 0 ≤ t.2) :
    termsSum l ≤ 0 := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    obtain ⟨sg, e⟩ := t
    obtain ⟨hs, _⟩ := h _ List.mem_cons_self
    have := ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    subst hs
    rw [countSumCons, countValFalse]
    have := countPow2Nonneg e
    omega

private theorem countRunsSubs (l : List Term) (h : ∀ t ∈ l, t.1 = false ∧ 0 ≤ t.2) :
    ∀ a : ℤ, 0 ≤ a + termsSum l → runs (a + termsSum l) ≤ runs a + l.length := by
  induction l with
  | nil => intro a _; simp [countSumNil]
  | cons t l ih =>
    intro a ha
    obtain ⟨sg, e⟩ := t
    have hs : sg = false := (h _ List.mem_cons_self).1
    have he : 0 ≤ e := (h _ List.mem_cons_self).2
    have hl : ∀ t ∈ l, t.1 = false ∧ 0 ≤ t.2 := fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    subst hs
    have e1 : a + termsSum ((false, e) :: l) = a - pow2 e + termsSum l := by
      rw [countSumCons, countValFalse]
      ring
    rw [e1] at ha ⊢
    have hn := countSumNonpos l hl
    have pe := countPow2Pos he
    have h1 := ih hl (a - pow2 e) ha
    have h2 := (countRunsStep a e (by omega) he).2 (by omega)
    rw [List.length_cons]
    push_cast
    omega

theorem countRunsOmega (x : ℤ) (n : ℕ) : 0 ≤ x → omegaLe x n → runs x ≤ n := by
  rintro hx ⟨l, hn, hok, rfl⟩
  have e := countSumFilter Prod.fst l
  have len := countLenFilter Prod.fst l
  have hP : ∀ t ∈ l.filter Prod.fst, t.1 = true ∧ 0 ≤ t.2 := by
    intro t ht
    rw [List.mem_filter] at ht
    exact ⟨ht.2, hok t ht.1⟩
  have hN : ∀ t ∈ l.filter (fun t ↦ !t.1), t.1 = false ∧ 0 ≤ t.2 := by
    intro t ht
    rw [List.mem_filter] at ht
    exact ⟨by simpa using ht.2, hok t ht.1⟩
  have h1 := (countRunsAdds _ 0 hP le_rfl).2
  rw [zero_add, countRunsZero, zero_add] at h1
  rw [e] at hx ⊢
  have h2 := countRunsSubs _ hN _ hx
  omega

private theorem countOmegaWeaken {x : ℤ} {a b : ℕ} (h : omegaLe x a) (hab : a ≤ b) :
    omegaLe x b := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, h1.trans hab, h2⟩

private theorem countOmegaZero (n : ℕ) : omegaLe 0 n :=
  ⟨[], Nat.zero_le _, fun _ h ↦ absurd h List.not_mem_nil, rfl⟩

private theorem countOmegaAdd {x y : ℤ} {a b : ℕ} (h : omegaLe x a) (h' : omegaLe y b) :
    omegaLe (x + y) (a + b) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨m, g1, g2, g3⟩ := h'
  refine ⟨l ++ m, ?_, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h2 t ht
    · exact g2 t ht
  · rw [countSumAppend, h3, g3]

private theorem countOmegaNeg {x : ℤ} {a : ℕ} (h : omegaLe x a) : omegaLe (-x) a := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine ⟨l.map fun t ↦ (!t.1, t.2), ?_, ?_, ?_⟩
  · rwa [List.length_map]
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact h2 u hu
  · clear h1 h2
    induction l with
    | nil => simp [countSumNil]
    | cons t l ih =>
      obtain ⟨sg, e⟩ := t
      rw [List.map_cons, countSumCons, countSumCons, ih]
      cases sg <;> simp only [termVal, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false] <;> ring

private theorem countShiftOk {k : ℤ} {l : List Term} (hk : 0 ≤ k) (h : termsOk l) :
    termsOk (shiftTerms k l) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact add_nonneg (h u hu) hk

private theorem countShiftSum {k : ℤ} {l : List Term} (hk : 0 ≤ k) (h : termsOk l) :
    termsSum (shiftTerms k l) = termsSum l * pow2 k := by
  induction l with
  | nil => simp [shiftTerms, countSumNil]
  | cons t l ih =>
    obtain ⟨sg, e⟩ := t
    have he : 0 ≤ e := h _ List.mem_cons_self
    have ih' := ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    unfold shiftTerms at ih' ⊢
    rw [List.map_cons, countSumCons, countSumCons, ih']
    have hv : termVal (sg, e + k) = termVal (sg, e) * pow2 k := by
      cases sg
      · rw [countValFalse, countValFalse, countPow2Add he hk, neg_mul]
      · rw [countValTrue, countValTrue, countPow2Add he hk]
    rw [hv]
    ring

private theorem countOmegaScale {x : ℤ} {a : ℕ} (k : ℤ) (h : omegaLe x a) :
    omegaLe (x * pow2 k) a := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨l, h1, h2, rfl⟩ := h
    refine ⟨shiftTerms k l, ?_, countShiftOk hk h2, countShiftSum hk h2⟩
    rwa [shiftTerms, List.length_map]
  · rw [countPow2Neg hk, mul_zero]
    exact countOmegaZero _

private theorem countOmegaPow (k : ℤ) : omegaLe (pow2 k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · refine ⟨[(true, k)], le_rfl, ?_, ?_⟩
    · intro t ht
      rw [List.mem_singleton] at ht
      subst ht
      exact hk
    · rw [countSumCons, countSumNil, countValTrue, add_zero]
  · rw [countPow2Neg hk]
    exact countOmegaZero _

private theorem countIns (n : ℕ) : ∀ (l : List Term) (t : Term), l.length = n →
    (l.map Prod.snd).Nodup → termsOk l → 0 ≤ t.2 →
      ∃ l' : List Term, (l'.map Prod.snd).Nodup ∧ termsOk l' ∧ l'.length ≤ l.length + 1 ∧
        termsSum l' = termVal t + termsSum l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l t hn hd hok ht
    by_cases hmem : t.2 ∈ l.map Prod.snd
    · obtain ⟨u, hu, hut⟩ := List.mem_map.mp hmem
      have hp := List.perm_cons_erase hu
      have hsum : termsSum l = termVal u + termsSum (l.erase u) := countSumPerm hp
      have hlen : l.length = (l.erase u).length + 1 := hp.length_eq
      have hd' : ((l.erase u).map Prod.snd).Nodup := hd.sublist (List.erase_sublist.map _)
      have hok' : termsOk (l.erase u) := fun x hx ↦ hok x (List.erase_sublist.subset hx)
      obtain ⟨a, e⟩ := t
      obtain ⟨b, f⟩ := u
      have hfe : f = e := hut
      subst hfe
      have hf : 0 ≤ f := ht
      by_cases hab : b = a
      · subst hab
        obtain ⟨l', h1, h2, h3, h4⟩ := ih (l.erase (b, f)).length (by omega)
          (l.erase (b, f)) (b, f + 1) rfl hd' hok' (show 0 ≤ f + 1 by omega)
        refine ⟨l', h1, h2, by omega, ?_⟩
        have hv : termVal (b, f + 1) = termVal (b, f) + termVal (b, f) := by
          cases b
          · rw [countValFalse, countValFalse, countPow2Succ hf]
            ring
          · rw [countValTrue, countValTrue, countPow2Succ hf]
            ring
        rw [h4, hsum, hv]
        ring
      · refine ⟨l.erase (b, f), hd', hok', by omega, ?_⟩
        have hv : termVal (a, f) + termVal (b, f) = 0 := by
          cases a <;> cases b
          · exact absurd rfl hab
          · rw [countValFalse, countValTrue, neg_add_cancel]
          · rw [countValTrue, countValFalse, add_neg_cancel]
          · exact absurd rfl hab
        rw [hsum, ← add_assoc, hv, zero_add]
    · refine ⟨t :: l, ?_, ?_, le_rfl, countSumCons _ _⟩
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨hmem, hd⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ht
        · exact hok x hx

private theorem countDistinct {x : ℤ} {n : ℕ} (h : omegaLe x n) :
    ∃ l : List Term, (l.map Prod.snd).Nodup ∧ termsOk l ∧ l.length ≤ n ∧ termsSum l = x := by
  obtain ⟨l, hn, hok, rfl⟩ := h
  suffices h : ∃ l' : List Term, (l'.map Prod.snd).Nodup ∧ termsOk l' ∧ l'.length ≤ l.length ∧
      termsSum l' = termsSum l by
    obtain ⟨l', h1, h2, h3, h4⟩ := h
    exact ⟨l', h1, h2, h3.trans hn, h4⟩
  clear hn
  induction l with
  | nil => exact ⟨[], List.nodup_nil, hok, le_rfl, rfl⟩
  | cons t l ih =>
    obtain ⟨l', h1, h2, h3, h4⟩ := ih fun x hx ↦ hok x (List.mem_cons_of_mem _ hx)
    obtain ⟨m, g1, g2, g3, g4⟩ := countIns l'.length l' t rfl h1 h2 (hok _ List.mem_cons_self)
    refine ⟨m, g1, g2, ?_, ?_⟩
    · rw [List.length_cons]
      omega
    · rw [g4, h4, countSumCons]

private theorem countNodupFilter (f : Term → Bool) {l : List Term}
    (h : (l.map Prod.snd).Nodup) : ((l.filter f).map Prod.snd).Nodup :=
  h.sublist (List.filter_sublist.map _)

private theorem countDistinctBound (r : ℕ) : ∀ l : List Term, (l.map Prod.snd).Nodup →
    (∀ t ∈ l, 0 ≤ t.2 ∧ t.2 < r) → -2 ^ r < termsSum l ∧ termsSum l < 2 ^ r := by
  induction r with
  | zero =>
    intro l _ h
    cases l with
    | nil => simp [countSumNil]
    | cons t l =>
      have := h t List.mem_cons_self
      omega
  | succ r ih =>
    intro l hd hf
    have pr : (0 : ℤ) < 2 ^ r := by positivity
    have e := countSumFilter (fun t ↦ decide (t.2 = (r : ℤ))) l
    have hA := ih (l.filter fun t ↦ !decide (t.2 = (r : ℤ))) (countNodupFilter _ hd) (by
      intro t ht
      rw [List.mem_filter] at ht
      have h1 := hf t ht.1
      have h2 : t.2 ≠ (r : ℤ) := by simpa using ht.2
      omega)
    have hB : -2 ^ r ≤ termsSum (l.filter fun t ↦ decide (t.2 = (r : ℤ))) ∧
        termsSum (l.filter fun t ↦ decide (t.2 = (r : ℤ))) ≤ 2 ^ r := by
      have D := countNodupFilter (fun t ↦ decide (t.2 = (r : ℤ))) hd
      have E : ∀ t ∈ l.filter (fun t ↦ decide (t.2 = (r : ℤ))), t.2 = (r : ℤ) := by
        intro t ht
        rw [List.mem_filter] at ht
        simpa using ht.2
      revert D E
      generalize l.filter (fun t ↦ decide (t.2 = (r : ℤ))) = m
      intro D E
      match m, D, E with
      | [], _, _ =>
        rw [countSumNil]
        omega
      | [a], _, E =>
        have ea := E a List.mem_cons_self
        obtain ⟨sg, k⟩ := a
        have ek : k = (r : ℤ) := ea
        rw [countSumCons, countSumNil, add_zero, ek]
        cases sg
        · rw [countValFalse, countPow2Nat]
          omega
        · rw [countValTrue, countPow2Nat]
          omega
      | a :: b :: m, D, E =>
        have ea := E a List.mem_cons_self
        have eb := E b (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [List.map_cons, List.map_cons, List.nodup_cons] at D
        refine absurd ?_ D.1
        rw [ea, eb]
        exact List.mem_cons_self
    rw [pow_succ', e]
    omega

private theorem countSumHigh (r : ℤ) (l : List Term) (h : ∀ t ∈ l, r ≤ t.2) (hr : 0 ≤ r) :
    termsOk (shiftTerms (-r) l) ∧ termsSum l = termsSum (shiftTerms (-r) l) * pow2 r := by
  have ok : termsOk (shiftTerms (-r) l) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have := h u hu
    change 0 ≤ u.2 + -r
    omega
  refine ⟨ok, ?_⟩
  rw [← countShiftSum hr ok]
  have e : shiftTerms r (shiftTerms (-r) l) = l := by
    unfold shiftTerms
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id l)
    intro t _
    obtain ⟨sg, k⟩ := t
    simp
  rw [e]

private theorem countOmegaSplit (x : ℤ) (n : ℕ) (r : ℤ) (hx : omegaLe x n) (hr : 0 ≤ r) :
    ∃ h, h ≤ n ∧ omegaLe (x % pow2 r) (h + 1) ∧ omegaLe (x / pow2 r) (n - h + 1) := by
  have pr := countPow2Pos hr
  obtain ⟨l, hd, hok, hn, hE⟩ := countDistinct hx
  have ES := countSumFilter (fun t ↦ decide (t.2 < r)) l
  have EL := countLenFilter (fun t ↦ decide (t.2 < r)) l
  have B : -pow2 r < termsSum (l.filter fun t ↦ decide (t.2 < r)) ∧
      termsSum (l.filter fun t ↦ decide (t.2 < r)) < pow2 r := by
    rw [countPow2Eq hr]
    refine countDistinctBound _ _ (countNodupFilter _ hd) ?_
    intro t ht
    rw [List.mem_filter] at ht
    have h1 := hok t ht.1
    have h2 : t.2 < r := by simpa using ht.2
    omega
  obtain ⟨okh, eh⟩ := countSumHigh r (l.filter fun t ↦ !decide (t.2 < r)) (by
    intro t ht
    rw [List.mem_filter] at ht
    have h2 : ¬t.2 < r := by simpa using ht.2
    omega) hr
  have Olo : omegaLe (termsSum (l.filter fun t ↦ decide (t.2 < r)))
      (l.filter fun t ↦ decide (t.2 < r)).length :=
    ⟨_, le_rfl, fun t ht ↦ hok t (List.mem_filter.mp ht).1, rfl⟩
  have Ohi : omegaLe (termsSum (shiftTerms (-r) (l.filter fun t ↦ !decide (t.2 < r))))
      (n - (l.filter fun t ↦ decide (t.2 < r)).length) := by
    refine ⟨_, ?_, okh, rfl⟩
    rw [shiftTerms, List.length_map]
    omega
  refine ⟨(l.filter fun t ↦ decide (t.2 < r)).length, by omega, ?_⟩
  rw [← hE, ES, eh]
  generalize termsSum (l.filter fun t ↦ decide (t.2 < r)) = lo at B Olo ⊢
  generalize termsSum (shiftTerms (-r) (l.filter fun t ↦ !decide (t.2 < r))) = H at Ohi ⊢
  rcases le_or_gt 0 lo with S | S
  · rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ pr.ne',
      Int.emod_eq_of_lt S B.2, Int.ediv_eq_zero_of_lt S B.2, zero_add]
    exact ⟨countOmegaWeaken Olo (by omega), countOmegaWeaken Ohi (by omega)⟩
  · have e : lo + H * pow2 r = (lo + pow2 r) + (H - 1) * pow2 r := by ring
    have h1 : 0 ≤ lo + pow2 r := by omega
    have h2 : lo + pow2 r < pow2 r := by omega
    rw [e, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ pr.ne',
      Int.emod_eq_of_lt h1 h2, Int.ediv_eq_zero_of_lt h1 h2, zero_add]
    have e2 : H - 1 = H + -pow2 0 := rfl
    rw [e2]
    exact ⟨countOmegaAdd Olo (countOmegaPow r),
      countOmegaAdd Ohi (countOmegaNeg (countOmegaPow 0))⟩

private theorem countModDouble {a g q : ℤ} (hg : 0 ≤ g) (hg' : g ≤ 1) (hq : 1 ≤ q) :
    (2 * a + g) % pow2 q = 2 * (a % pow2 (q - 1)) + g := by
  have P := countPow2Pos (show 0 ≤ q - 1 by omega)
  have E : pow2 q = 2 * pow2 (q - 1) := by
    rw [← countPow2Succ (by omega)]
    congr 1
    ring
  have h1 := Int.emod_nonneg a P.ne'
  have h2 := Int.emod_lt_of_pos a P
  have e : 2 * a + g
      = (2 * (a % pow2 (q - 1)) + g) + (2 * pow2 (q - 1)) * (a / pow2 (q - 1)) := by
    have := Int.emod_add_mul_ediv a (pow2 (q - 1))
    linear_combination -2 * this
  rw [E]
  conv_lhs => rw [e]
  rw [Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem countSegLenCons (s : Segment) (t : List Segment) :
    segLen (s :: t) = s.1 + segLen t := by
  simp [segLen]

private theorem countSegLenNil : segLen [] = 0 := rfl

private theorem countSegLenNonneg (l : List Segment) (h : ∀ s ∈ l, 2 ≤ s.1) : 0 ≤ segLen l := by
  induction l with
  | nil => exact le_rfl
  | cons s t ih =>
    have h1 := h s List.mem_cons_self
    have h2 := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [countSegLenCons]
    omega

private theorem countParseLeaf (n : ℕ) (z : ℤ) (c : QDigit) (hz : 0 ≤ z)
    (h4 : n % 4 = 2 ∨ n % 4 = 3) :
    z + 2 ≤ segLen [(z + 2, c)] ∧ (∀ s ∈ [(z + 2, c)], 2 ≤ s.1) ∧
      n.testBit (segLen [(z + 2, c)] - z - 1).toNat = true ∧
      (([(z + 2, c)] : List Segment).length : ℤ)
        ≤ runs ((n : ℤ) % pow2 (segLen [(z + 2, c)] - z)) ∧
      ones ((n : ℤ) % pow2 (segLen [(z + 2, c)] - z))
        ≤ (([(z + 2, c)] : List Segment).length : ℤ) + 1 := by
  have e1 : segLen [(z + 2, c)] = z + 2 := by
    rw [countSegLenCons, countSegLenNil, add_zero]
  have e2 : z + 2 - z = 2 := by ring
  have e3 : (2 - 1 : ℤ).toNat = 1 := rfl
  rw [e1, e2, e3, show pow2 2 = 4 from rfl, List.length_singleton]
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · intro s hs
    rw [List.mem_singleton] at hs
    subst hs
    change 2 ≤ z + 2
    omega
  · rw [Nat.testBit_add_one, Nat.testBit_zero]
    exact decide_eq_true (by omega)
  · have r1 : runs 1 = 1 := by
      have h := countRunsOdd (a := 0) le_rfl
      rw [countRunsZero] at h
      simpa using h
    have r2 : runs 2 = 1 := by
      have h := countRunsEven 1
      rw [mul_one, r1] at h
      exact h
    have r3 : runs 3 = 1 := by
      have h := countRunsOdd (a := 1) zero_le_one
      rw [r1] at h
      simpa using h
    have o2 : ones 2 = 1 := by
      have h := countOnesTwoMul 1
      rw [mul_one, countOnesOne] at h
      exact h
    have o3 : ones 3 = 2 := by
      have h := countOnesOdd (a := 1) zero_le_one
      rw [countOnesOne] at h
      simpa using h
    rcases h4 with h4 | h4
    · have e : (n : ℤ) % 4 = 2 := by omega
      rw [e, r2, o2]
      omega
    · have e : (n : ℤ) % 4 = 3 := by omega
      rw [e, r3, o3]
      omega

private theorem countParseSome (n : ℕ) : ∀ (z : ℤ) (l : List Segment) (u : ℤ),
    parsePos n z = some (l, u) → 0 ≤ z →
      z + 2 ≤ segLen l ∧ (∀ s ∈ l, 2 ≤ s.1) ∧
        n.testBit (segLen l - z - 1).toNat = true ∧
        (l.length : ℤ) ≤ runs ((n : ℤ) % pow2 (segLen l - z)) ∧
        ones ((n : ℤ) % pow2 (segLen l - z)) ≤ (l.length : ℤ) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z l u h hz
    rw [parsePos] at h
    split_ifs at h with h0 h1 h2 h3
    · obtain ⟨A, B, C, D, E⟩ := ih (n / 4) (by omega) (z + 2) l u h (by omega)
      have e1 : segLen l - (z + 2) = segLen l - z - 2 := by ring
      rw [e1] at C D E
      have hq : 2 ≤ segLen l - z - 2 + 2 ∧ 2 ≤ segLen l - z := by omega
      have eN : (n : ℤ) = 2 * (2 * ((n / 4 : ℕ) : ℤ) + 0) + 0 := by omega
      have EM : (n : ℤ) % pow2 (segLen l - z)
          = 2 * (2 * (((n / 4 : ℕ) : ℤ) % pow2 (segLen l - z - 2))) := by
        conv_lhs => rw [eN]
        rw [countModDouble le_rfl zero_le_one (by omega),
          countModDouble le_rfl zero_le_one (by omega), add_zero, add_zero,
          show segLen l - z - 1 - 1 = segLen l - z - 2 by ring]
      refine ⟨by omega, B, ?_, ?_, ?_⟩
      · have et : (segLen l - z - 1).toNat = (segLen l - z - 2 - 1).toNat + 1 + 1 := by omega
        rw [et, Nat.testBit_add_one, Nat.testBit_add_one, Nat.div_div_eq_div_mul]
        exact C
      · rw [EM, countRunsEven, countRunsEven]
        exact D
      · rw [EM, countOnesTwoMul, countOnesTwoMul]
        exact E
    · obtain ⟨⟨l0, u0⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨A, B, C, D, E⟩ := ih (n / 4) (by omega) 0 l0 u0 hp le_rfl
      rw [sub_zero] at C D E
      have el : segLen ((z + 2, QDigit.one) :: l0) = z + 2 + segLen l0 := countSegLenCons _ _
      have eq : z + 2 + segLen l0 - z = segLen l0 + 2 := by ring
      rw [el, eq, List.length_cons]
      have eN : (n : ℤ) = 2 * (2 * ((n / 4 : ℕ) : ℤ) + 0) + 1 := by omega
      have EM : (n : ℤ) % pow2 (segLen l0 + 2)
          = 2 * (2 * (((n / 4 : ℕ) : ℤ) % pow2 (segLen l0))) + 1 := by
        conv_lhs => rw [eN]
        rw [countModDouble zero_le_one le_rfl (by omega),
          countModDouble le_rfl zero_le_one (by omega), add_zero,
          show segLen l0 + 2 - 1 - 1 = segLen l0 by ring]
      have Hw : 0 ≤ ((n / 4 : ℕ) : ℤ) % pow2 (segLen l0) :=
        Int.emod_nonneg _ (countPow2Pos (by omega)).ne'
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · change 2 ≤ z + 2
          omega
        · exact B s hs
      · have et : (segLen l0 + 2 - 1).toNat = (segLen l0 - 1).toNat + 1 + 1 := by omega
        rw [et, Nat.testBit_add_one, Nat.testBit_add_one, Nat.div_div_eq_div_mul]
        exact C
      · have r4 : ∀ w : ℤ, 0 ≤ w → runs (2 * (2 * w) + 1) = runs w + 1 := by
          intro w hw
          rw [countRunsOdd (by omega), countRunsEven, ite_eq_left (by omega)]
        rw [EM, r4 _ Hw, countOnesOdd (by omega), countOnesTwoMul, Nat.cast_add, Nat.cast_one]
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact countParseLeaf n z _ hz (Or.inl h3)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact countParseLeaf n z _ hz (Or.inr (by omega))

private theorem countParseNone (n : ℕ) : ∀ z : ℤ, parsePos n z = none → ones n = runs n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z h
    rw [parsePos] at h
    split_ifs at h with h0 h1 h2
    · rw [h0, Nat.cast_zero, countOnesZero, countRunsZero]
    · have eN : (n : ℤ) = 2 * (2 * ((n / 4 : ℕ) : ℤ)) := by omega
      rw [eN, countOnesTwoMul, countOnesTwoMul, countRunsEven, countRunsEven]
      exact ih (n / 4) (by omega) _ h
    · rw [Option.map_eq_none_iff] at h
      have eN : (n : ℤ) = 2 * (2 * ((n / 4 : ℕ) : ℤ)) + 1 := by omega
      have hw : (0 : ℤ) ≤ ((n / 4 : ℕ) : ℤ) := Int.natCast_nonneg _
      rw [eN, countOnesOdd (by omega), countOnesTwoMul, countRunsOdd (by omega),
        countRunsEven, ite_eq_left (by omega), ih (n / 4) (by omega) _ h]

private theorem countReadSegsOk (z : ReadingStart) : ∀ s ∈ readSegs z, 2 ≤ s.1 := by
  unfold readSegs
  split
  · next l u h => exact (countParseSome _ 0 l u h le_rfl).2.1
  · exact fun _ h ↦ absurd h List.not_mem_nil

private theorem countVsegsOk (z : ReadingStart) : ∀ s ∈ vsegs z, 2 ≤ s.1 := by
  intro s hs
  unfold vsegs at hs
  split at hs
  · exact countReadSegsOk z s hs
  · exact countReadSegsOk z s (List.mem_of_mem_tail hs)

private theorem countVsegsLen (z : ReadingStart) : (vsegs z).length ≤ (readSegs z).length := by
  unfold vsegs
  split
  · exact le_rfl
  · rw [List.length_tail]
    omega

private theorem countStartPos (z : ReadingStart) (h : startOk z = true) : 0 < z.A := by
  unfold startOk startInRange at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

private theorem countAX (z : ReadingStart) (h : startOk z = true) :
    ∃ k, 0 ≤ k ∧ z.A = pow2 k * stX z ∧ 0 < stX z ∧ stR z = (stQ z).map fun q ↦ q - k := by
  have HA := countStartPos z h
  cases ha : z.aux
  · obtain ⟨E, _, K⟩ := coordXScale z ha HA
    have hk : 0 ≤ stK z - 1 := by omega
    have pk := countPow2Pos hk
    refine ⟨stK z - 1, hk, E, ?_, ?_⟩
    · exact pos_of_mul_pos_right (E ▸ HA) pk.le
    · unfold stR
      congr 1
      funext q
      rw [ha]
      simp only [Bool.false_eq_true, ite_false]
      ring
  · have ex : stX z = z.A := by
      unfold stX
      rw [ha, ite_eq_left rfl]
    refine ⟨0, le_rfl, ?_, ?_, ?_⟩
    · rw [ex, show pow2 0 = 1 from rfl, one_mul]
    · rwa [ex]
    · unfold stR
      congr 1
      funext q
      rw [ha, ite_eq_left rfl, sub_zero]

private theorem countRunsPow2Mul {j y : ℤ} (hj : 0 ≤ j) : runs (pow2 j * y) = runs y := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  rw [countPow2Nat]
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, countRunsEven, ih (Int.natCast_nonneg n)]

private theorem countReadX (z : ReadingStart) (r : ℤ) (h : startOk z = true)
    (hr : stR z = some r) :
    ∃ k u, parse z.A = some (readSegs z, u) ∧ 0 ≤ k ∧ rdQ z = r + k ∧
      z.A = pow2 k * stX z ∧ 1 ≤ r ∧ 0 < stX z ∧
      z.A % pow2 (rdQ z) = pow2 k * (stX z % pow2 r) ∧
      (stX z).testBit (r - 1).toNat = true ∧
      ((readSegs z).length : ℤ) ≤ runs (stX z % pow2 r) ∧
      ones (stX z % pow2 r) ≤ ((readSegs z).length : ℤ) + 1 := by
  have HA := countStartPos z h
  obtain ⟨k, hk, E, hx, er⟩ := countAX z h
  rw [er] at hr
  unfold stQ at hr
  cases hp : parse z.A with
  | none =>
    rw [hp] at hr
    cases hr
  | some v =>
    obtain ⟨l, u⟩ := v
    rw [hp] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    have El : readSegs z = l := by
      unfold readSegs
      rw [hp]
    unfold rdQ
    rw [El]
    obtain ⟨A, B, C, D, F⟩ := countParseSome z.A.toNat 0 l u hp le_rfl
    have hA : ((z.A.toNat : ℕ) : ℤ) = z.A := Int.toNat_of_nonneg HA.le
    rw [sub_zero] at C D F
    rw [hA] at D F
    have Eq : segLen l = r + k := by omega
    have pk := countPow2Pos hk
    have R1 : 1 ≤ r := by
      by_contra R
      have M : z.A % pow2 (segLen l) = 0 := by
        have hd : pow2 (segLen l) ∣ pow2 k := countPow2Dvd (by omega) (by omega)
        refine Int.emod_eq_zero_of_dvd ?_
        conv_rhs => rw [E]
        exact hd.mul_right _
      rw [M, countRunsZero] at D
      have : l = [] := List.length_eq_zero_iff.mp (by omega)
      rw [this, countSegLenNil] at A
      omega
    have pr := countPow2Pos (show 0 ≤ r by omega)
    have M : z.A % pow2 (segLen l) = pow2 k * (stX z % pow2 r) := by
      rw [Eq, add_comm r k, countPow2Add hk (by omega)]
      conv_lhs => arg 1; rw [E]
      exact Int.mul_emod_mul_of_pos _ _ pk
    have Hm : 0 ≤ stX z % pow2 r := Int.emod_nonneg _ pr.ne'
    rw [M, countRunsPow2Mul hk] at D
    rw [M, countOnesPow2Mul hk Hm] at F
    refine ⟨k, u, rfl, hk, Eq, E, R1, hx, M, ?_, D, F⟩
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hx.le
    have eA : z.A.toNat = 2 ^ k.toNat * m := by
      have : z.A = ((2 ^ k.toNat * m : ℕ) : ℤ) := by
        rw [E, countPow2Eq hk, hm]
        push_cast
        rfl
      rw [this, Int.toNat_natCast]
    rw [eA, Nat.testBit_two_pow_mul, Bool.and_eq_true] at C
    rw [hm]
    have et : (segLen l - 1).toNat - k.toNat = (r - 1).toNat := by omega
    rw [et] at C
    exact C.2

theorem count51Read (z : ReadingStart) (r : ℤ) (n : ℕ) :
    startOk z = true → stR z = some r → omegaLe (stX z) n →
      ones (stX z % pow2 r) ≤ n + 2 ∧ ((readSegs z).length : ℤ) ≤ n + 1 := by
  intro h hr ho
  obtain ⟨k, u, _, _, _, _, R1, _, _, _, L, O⟩ := countReadX z r h hr
  obtain ⟨m, hm, Om, _⟩ := countOmegaSplit (stX z) n r ho (by omega)
  have Hm : 0 ≤ stX z % pow2 r := Int.emod_nonneg _ (countPow2Pos (by omega)).ne'
  have := countRunsOmega _ _ Hm Om
  omega

theorem count51Prefix (z : ReadingStart) (n : ℕ) (t : ℤ) :
    startOk z = true → stR z = none → omegaLe (stX z) n → 0 ≤ t →
      ones (stX z % pow2 t) ≤ n + 2 := by
  intro h hr ho ht
  have HA := countStartPos z h
  obtain ⟨k, hk, E, hx, er⟩ := countAX z h
  rw [er] at hr
  unfold stQ at hr
  rw [Option.map_eq_none_iff, Option.map_eq_none_iff] at hr
  have S := countParseNone z.A.toNat 0 hr
  rw [Int.toNat_of_nonneg HA.le, E, countRunsPow2Mul hk, countOnesPow2Mul hk hx.le] at S
  have h1 := countRunsOmega (stX z) n hx.le ho
  have Q := countPiOnes t hx.le
  rw [countPiEq _ ht] at Q
  omega

private theorem countNextInv (z z' : ReadingStart) (h : next z = some z') :
    startOk z = true ∧
      ∃ o, read z = some o ∧ nextRaw z o = some z' ∧ startInRange z' = true := by
  unfold next at h
  split_ifs at h with hs
  obtain ⟨o, ho, h2⟩ := Option.bind_eq_some_iff.mp h
  rw [Option.filter_eq_some_iff] at h2
  exact ⟨hs, o, ho, h2⟩

private theorem countReadInv (z : ReadingStart) (o : ReadResult) (h : read z = some o) :
    o.D = rdD z ∧ o.e = rdE z ∧ o.q = rdQ z ∧ rdQ z < z.p := by
  unfold read at h
  unfold rdD rdE rdQ readSegs
  cases hp : parse z.A with
  | none =>
    rw [hp] at h
    cases h
  | some v =>
    obtain ⟨l, u⟩ := v
    rw [hp] at h
    dsimp only at h ⊢
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, hc.2.1⟩

private theorem countRetInv (d v a : ℤ) (z' : ReadingStart) (h : ret d v a = some z') :
    z' = retStart d v a := by
  unfold ret at h
  split_ifs at h
  exact (Option.some.inj h).symm

private theorem countRetFacts (d v a : ℤ) (z' : ReadingStart) (h : ret d v a = some z') :
    z'.p = z'.M - 1 ∧ z'.aux = false ∧ z'.h ≠ .H := by
  rw [countRetInv d v a z' h]
  refine ⟨rfl, rfl, ?_⟩
  change (if retBeta a = 1 then Mark.S else Mark.blank) ≠ Mark.H
  split_ifs <;> decide

private theorem countRawShape (z : ReadingStart) (o : ReadResult) (z' : ReadingStart)
    (h : nextRaw z o = some z') :
    ((z'.p = z'.M - 1 ∧ z'.aux = false ∧ z'.h ≠ .H) ∨
      ((z'.p = z'.M - 2 ∨ z'.p = z'.M - 1) ∧ z'.aux = true ∧ z'.h ≠ .blank)) ∧
      (z.h = .blank → z'.aux = true → o.D - 2 ≤ z'.p) := by
  unfold nextRaw at h
  dsimp only at h
  cases hh : z.h <;> rw [hh] at h <;> dsimp only at h
  · split_ifs at h with c1 c2 c3
    · simp only [Option.some.injEq] at h
      subst h
      obtain ⟨_, _, c⟩ := c1
      dsimp only
      refine ⟨Or.inr ⟨c, rfl, by decide⟩, fun _ _ ↦ by omega⟩
    · simp only [Option.some.injEq] at h
      subst h
      dsimp only
      refine ⟨Or.inr ⟨Or.inr (by omega), rfl, by decide⟩, fun _ _ ↦ by omega⟩
    · have R := countRetFacts _ _ _ _ h
      refine ⟨Or.inl R, fun _ ha ↦ ?_⟩
      rw [R.2.1] at ha
      cases ha
  · have R := countRetFacts _ _ _ _ h
    exact ⟨Or.inl R, fun e ↦ by cases e⟩
  · split_ifs at h
    have R := countRetFacts _ _ _ _ h
    exact ⟨Or.inl R, fun e ↦ by cases e⟩

private theorem countNextOk (z z' : ReadingStart) (h : next z = some z') : startOk z' = true := by
  obtain ⟨_, o, _, N, R⟩ := countNextInv z z' h
  obtain ⟨S, _⟩ := countRawShape z o z' N
  unfold startOk
  rw [R, Bool.true_and]
  rcases S with ⟨P, A, M⟩ | ⟨P, A, M⟩
  · rw [A]
    simp [P, M]
  · rw [A]
    simp [P, M]

private theorem countNextFacts (z z' : ReadingStart) (h : next z = some z') :
    rdQ z < z.p ∧ (z.M - 2 ≤ z.p ∧ z.p ≤ z.M - 1) ∧
      (z.h = .blank → z'.aux = true → rdD z - 2 ≤ z'.p) := by
  obtain ⟨S, o, Rd, N, _⟩ := countNextInv z z' h
  obtain ⟨ED, _, _, Q⟩ := countReadInv z o Rd
  refine ⟨Q, ?_, ?_⟩
  · unfold startOk at S
    simp only [Bool.and_eq_true, decide_eq_true_eq] at S
    have := S.1.2
    omega
  · have F := (countRawShape z o z' N).2
    rwa [ED] at F

private theorem countSegK (s : Segment) (h : 2 ≤ s.1) : 1 ≤ segK s ∧ segK s ≤ s.1 := by
  unfold segK
  split <;> omega

private theorem countOmegaSegSum (l : List Segment) (H : ∀ s ∈ l, 2 ≤ s.1) :
    ∀ c : ℤ, c = 1 ∨ c = 3 →
      ∃ y, segSum c l = 2 * y ∧ omegaLe y (2 * l.length + if c = 3 then 1 else 0) := by
  induction l with
  | nil => exact fun c _ ↦ ⟨0, rfl, countOmegaZero _⟩
  | cons s l ih =>
    intro c hc
    have Hl : ∀ x ∈ l, 2 ≤ x.1 := fun x hx ↦ H x (List.mem_cons_of_mem _ hx)
    have Hd := H s List.mem_cons_self
    obtain ⟨y, E, O⟩ := ih Hl 1 (Or.inl rfl)
    rw [ite_eq_right (by omega), add_zero] at O
    have K := (countSegK s Hd).1
    have P0 : 1 ≤ 3 * segLen (s :: l) / 2 := by
      have := countSegLenNonneg l Hl
      rw [countSegLenCons]
      omega
    have E1 : pow2 (3 * segLen (s :: l) / 2) * pow2 (segK s + 2)
        = 2 * pow2 (3 * segLen (s :: l) / 2 + segK s + 1) := by
      rw [← countPow2Add (by omega) (by omega), ← countPow2Succ (by omega)]
      congr 1
      ring
    have E2 : pow2 (3 * segLen (s :: l) / 2) = 2 * pow2 (3 * segLen (s :: l) / 2 - 1) := by
      rw [← countPow2Succ (by omega)]
      congr 1
      ring
    have es : segSum c (s :: l)
        = pow2 (3 * segLen (s :: l) / 2) * (pow2 (segK s + 2) - c) + segSum 1 l := rfl
    rcases hc with rfl | rfl
    · refine ⟨pow2 (3 * segLen (s :: l) / 2 + segK s + 1)
        + -pow2 (3 * segLen (s :: l) / 2 - 1) + y, ?_, ?_⟩
      · rw [es, E]
        linear_combination E1 - E2
      · refine countOmegaWeaken (countOmegaAdd (countOmegaAdd (countOmegaPow _)
          (countOmegaNeg (countOmegaPow _))) O) ?_
        rw [List.length_cons, ite_eq_right (by omega)]
        omega
    · refine ⟨pow2 (3 * segLen (s :: l) / 2 + segK s + 1)
        + -pow2 (3 * segLen (s :: l) / 2) + -pow2 (3 * segLen (s :: l) / 2 - 1) + y, ?_, ?_⟩
      · rw [es, E]
        linear_combination E1 - E2
      · refine countOmegaWeaken (countOmegaAdd (countOmegaAdd (countOmegaAdd (countOmegaPow _)
          (countOmegaNeg (countOmegaPow _))) (countOmegaNeg (countOmegaPow _))) O) ?_
        rw [List.length_cons, ite_eq_left rfl]
        omega

theorem count22 (z z' : ReadingStart) (n : ℕ) :
    next z = some z' → omegaLe (stX z) n → omegaLe (stX z') (2 * n + 16) := by
  intro N Ho
  have So := (countNextInv z z' N).1
  obtain ⟨r, Er, R1, _⟩ := coordRPos z z' N
  obtain ⟨k, u, _, _, _, _, _, Xp, _, _, Ls, _⟩ := countReadX z r So Er
  obtain ⟨h, Hh, Om, Ou⟩ := countOmegaSplit (stX z) n r Ho (by omega)
  have Hm : 0 ≤ stX z % pow2 r := Int.emod_nonneg _ (countPow2Pos (by omega)).ne'
  have Rn := countRunsOmega _ _ Hm Om
  have Lh : (readSegs z).length ≤ h + 1 := by omega
  rw [coord11X z z' r N Er]
  obtain ⟨y, Ey, Oy⟩ := countOmegaSegSum (readSegs z) (countReadSegsOk z) 3 (Or.inr rfl)
  rw [ite_eq_left rfl] at Oy
  have e1 : rdE z - rdEta z = 2 * y := by
    rw [← Ey]
    unfold rdE rdEta readE
    ring
  have e2 : pow2 (stJ z') * (2 * y) / 2 = y * pow2 (stJ z') := by
    rw [show pow2 (stJ z') * (2 * y) = 2 * (y * pow2 (stJ z')) by ring]
    exact Int.mul_ediv_cancel_left _ two_ne_zero
  rw [e1, e2]
  have E := (coordEta z z' N).1
  have O3 : omegaLe 3 2 := countOmegaAdd (countOmegaPow 1) (countOmegaPow 0)
  have O1 : omegaLe 1 2 := countOmegaWeaken (countOmegaPow 0) one_le_two
  have Od : omegaLe (retDelta z z') 2 := by
    unfold retDelta
    split
    · split
      · rcases E with E | E <;> rw [E]
        · exact countOmegaZero _
        · exact countOmegaNeg O1
      · exact O1
    · rcases E with E | E <;> rw [E]
      · exact O3
      · exact countOmegaNeg O3
  have P2 : ∀ j, omegaLe (pow2 j) 2 := fun j ↦ countOmegaWeaken (countOmegaPow j) one_le_two
  have Op : omegaLe (topPlus z z') 2 := by
    unfold topPlus
    split
    · split
      · split
        · exact countOmegaAdd (countOmegaPow _) (countOmegaNeg (countOmegaPow _))
        · rw [sub_zero]
          exact P2 _
      · exact P2 _
    · exact P2 _
  have Om' : omegaLe (topMinus z) 2 := by
    unfold topMinus
    split
    · have e : 12 * pow2 (rdL z) = pow2 (rdL z) * pow2 2 + pow2 (rdL z) * pow2 3 := by
        rw [show pow2 2 = 4 from rfl, show pow2 3 = 8 from rfl]
        ring
      rw [e]
      exact countOmegaAdd (countOmegaScale _ (countOmegaPow _))
        (countOmegaScale _ (countOmegaPow _))
    · rw [mul_comm, show (4 : ℤ) = pow2 2 from rfl]
      exact countOmegaWeaken (countOmegaScale _ (countOmegaPow _)) one_le_two
    · exact countOmegaZero _
  have eT : retBigT z z' = topPlus z z' + -topMinus z := sub_eq_add_neg _ _
  rw [mul_comm (pow2 (stJ z')) (stX z / pow2 r), eT, sub_eq_add_neg]
  refine countOmegaWeaken (countOmegaAdd (countOmegaAdd (countOmegaAdd
    (countOmegaScale _ Ou) Od) (countOmegaAdd Op (countOmegaNeg Om')))
    (countOmegaNeg (countOmegaScale _ Oy))) ?_
  omega

private theorem countStep (i : ℕ) (H : reading (i + 1) ≠ none) :
    next (rd i) = some (rd (i + 1)) ∧ reading i = some (rd i) ∧
      reading (i + 1) = some (rd (i + 1)) := by
  obtain ⟨z, z', A, B, C⟩ := coordReadingPrev i H
  have e1 : rd i = z := by
    unfold rd
    rw [A, Option.getD_some]
  have e2 : rd (i + 1) = z' := by
    unfold rd
    rw [B, Option.getD_some]
  rw [e1, e2]
  exact ⟨C, A, B⟩

private theorem countRd (i : ℕ) (H : reading i ≠ none) : reading i = some (rd i) := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp H
  unfold rd
  rw [hz, Option.getD_some]

private theorem countFromSucc (k : ℕ) :
    readingFromFirst (k + 1) = (readingFromFirst k).bind next := by
  rw [readingFromFirst]

private theorem countStartOk (i : ℕ) (H : reading i ≠ none) : startOk (rd i) = true := by
  have E := countRd i H
  unfold reading at E
  have O : origin + i = (79 + i) + 1 := by
    unfold origin
    omega
  rw [O, countFromSucc] at E
  obtain ⟨w, _, hw⟩ := Option.bind_eq_some_iff.mp E
  exact countNextOk _ _ hw

private theorem countR (i : ℕ) (H : reading (i + 1) ≠ none) :
    stR (rd i) = some (rlen i) ∧ 1 ≤ rlen i := by
  have A := (coordCStep i H).1
  obtain ⟨r, B, C, _⟩ := coordRPos _ _ (countStep i H).1
  rw [A] at B
  have e := Option.some.inj B
  exact ⟨A, by omega⟩

private theorem countCposGe (i : ℕ) (H : reading i ≠ none) : -(i : ℤ) ≤ cpos i :=
  (coordPos i H).2

private theorem countPrev (i : ℕ) (H : reading (i + 1) ≠ none) : reading i ≠ none := by
  rw [(countStep i H).2.1]
  exact Option.some_ne_none _

private theorem countZsumZero (f : ℕ → ℤ) : zsum f 0 = 0 := rfl

private theorem countZsumSucc (f : ℕ → ℤ) (n : ℕ) : zsum f (n + 1) = zsum f n + f n := by
  simp [zsum, List.range_succ]

private theorem countZsumLe (f g : ℕ → ℤ) (n : ℕ) (H : ∀ l, l < n → f l ≤ g l) :
    zsum f n ≤ zsum g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [countZsumSucc, countZsumSucc]
    exact add_le_add (ih fun l hl ↦ H l (by omega)) (H n (by omega))

private theorem countZsumMono (f : ℕ → ℤ) {m n : ℕ} (Hf : ∀ l, 0 ≤ f l) (H : m ≤ n) :
    zsum f m ≤ zsum f n := by
  induction H with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Nat.succ_eq_add_one, countZsumSucc]
    exact le_add_of_le_of_nonneg ih (Hf _)

private theorem countZsumScale (c : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    zsum (fun l ↦ c * f l) n = c * zsum f n := by
  induction n with
  | zero => rw [countZsumZero, countZsumZero, mul_zero]
  | succ n ih => rw [countZsumSucc, countZsumSucc, ih, mul_add]

private theorem countZsumDvd (k : ℤ) (f : ℕ → ℤ) {i n : ℕ} (H : i ≤ n)
    (Hf : ∀ l, i ≤ l → l < n → k ∣ f l) : k ∣ zsum f n - zsum f i := by
  induction H with
  | refl =>
    rw [sub_self]
    exact dvd_zero _
  | @step m hm ih =>
    have hm' : i ≤ m := hm
    rw [Nat.succ_eq_add_one, countZsumSucc,
      show zsum f m + f m - zsum f i = zsum f m - zsum f i + f m by ring]
    exact dvd_add (ih fun l h1 h2 ↦ Hf l h1 (by omega)) (Hf m hm' (by omega))

theorem countCSum (i : ℕ) :
    reading i ≠ none → cpos i = zsum (fun l ↦ rlen l - stJ (rd (l + 1))) i := by
  induction i with
  | zero => exact fun _ ↦ rfl
  | succ i ih =>
    intro H
    rw [countZsumSucc, ← ih (countPrev i H), (coordCStep i H).2]
    unfold bpos
    ring

private theorem countJ (z : ReadingStart) : stJ z = 0 ∨ stJ z = 2 := by
  unfold stJ
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem countCAbs (i : ℕ) : reading i ≠ none → |cpos i| ≤ zsum (fun l ↦ rlen l + 2) i := by
  induction i with
  | zero => exact fun _ ↦ le_rfl
  | succ i ih =>
    intro H
    have h1 := abs_le.mp (ih (countPrev i H))
    have E := (coordCStep i H).2
    have R := (countR i H).2
    rw [countZsumSucc, E, abs_le]
    unfold bpos
    rcases countJ (rd (i + 1)) with J | J <;> rw [J] <;> constructor <;> omega

private theorem countBoundedLe {m n : ℕ} (H : m ≤ n) (B : bounded n) : bounded m :=
  fun i hi ↦ B i (by omega)

private theorem countReading {i n : ℕ} (B : bounded n) (H : i ≤ n) : reading i ≠ none :=
  lenReal i (countBoundedLe H B)

private theorem countLength (n i : ℕ) (B : bounded n) (H : i < n) :
    stR (rd i) = some (rlen i) ∧ 1 ≤ rlen i ∧ rlen i * 10 ^ 12 ≤ Mz i ∧
      reading (i + 1) ≠ none := by
  have Rs : reading (i + 1) ≠ none := countReading B H
  obtain ⟨A, C⟩ := countR i Rs
  refine ⟨A, C, ?_, Rs⟩
  obtain ⟨z, r, E, F, G⟩ := B i H
  have e : rd i = z := by
    unfold rd
    rw [E, Option.getD_some]
  unfold rlen Mz
  rw [e, F, Option.getD_some]
  exact G

private theorem countMMono {i n : ℕ} (B : bounded n) (H : i ≤ n) : Mz i ≤ Mz n := by
  induction H with
  | refl => exact le_rfl
  | @step m _ ih =>
    have Bm : bounded m := countBoundedLe (Nat.le_succ m) B
    have h1 := ih Bm
    have h2 := len21Step m B
    have h3 := lenM m Bm
    rw [Nat.succ_eq_add_one]
    omega

theorem countCSmall (i : ℕ) : bounded i → |cpos i| * 10 ^ 11 ≤ Mz i := by
  intro B
  have S : zsum (fun l ↦ rlen l + 2) i * 10 ^ 11 ≤ Mz i := by
    induction i with
    | zero =>
      have := lenM 0 B
      rw [countZsumZero]
      omega
    | succ i ih =>
      have Bi : bounded i := countBoundedLe (Nat.le_succ i) B
      have h1 := ih Bi
      have h2 := (countLength (i + 1) i B (Nat.lt_succ_self i)).2.2.1
      have h3 := len21Step i B
      have h4 := lenM i Bi
      rw [countZsumSucc]
      omega
  have h := countCAbs i (countReading B le_rfl)
  omega

private theorem countPlusMinusLow (z z' : ReadingStart) (H : next z = some z') :
    0 < rdL z ∧ ∀ t ∈ plusTerms z z' ++ minusTerms z, rdL z ≤ t.2 := by
  obtain ⟨Q, P, F⟩ := countNextFacts z z' H
  have Q0 : 0 ≤ rdQ z := countSegLenNonneg _ (countReadSegsOk z)
  have ED : rdD z = z.M + 3 * rdQ z / 2 + 1 := rfl
  have El : rdL z = z.p - rdQ z := rfl
  have D1 : rdL z ≤ rdD z - 1 := by omega
  have D2 : rdL z ≤ rdD z + 1 := by omega
  refine ⟨by omega, ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · unfold plusTerms at ht
    split at ht
    · next hh =>
      split_ifs at ht with ha he
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact D1
        · rw [List.mem_singleton] at ht
          subst ht
          have := F hh ha
          change rdL z ≤ z'.p
          omega
      · rw [List.mem_singleton] at ht
        subst ht
        exact D1
      · rw [List.mem_singleton] at ht
        subst ht
        exact D2
    · rw [List.mem_singleton] at ht
      subst ht
      exact D2
  · unfold minusTerms at ht
    split at ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · change rdL z ≤ rdL z + 2
        omega
      · rw [List.mem_singleton] at ht
        subst ht
        change rdL z ≤ rdL z + 3
        omega
    · rw [List.mem_singleton] at ht
      subst ht
      change rdL z ≤ rdL z + 2
      omega
    · exact absurd ht List.not_mem_nil

private theorem countRdQ (z : ReadingStart) (r : ℤ) (Er : stR z = some r)
    (ha : z.aux = false) : rdQ z = r + stK z - 1 := by
  unfold stR stQ at Er
  unfold rdQ readSegs
  cases hp : parse z.A with
  | none =>
    rw [hp] at Er
    cases Er
  | some v =>
    obtain ⟨l, u⟩ := v
    rw [hp] at Er
    simp only [Option.map_some, Option.some.injEq, ha, Bool.false_eq_true, ite_false] at Er
    dsimp only
    omega

theorem countHighPos (s : ℤ) (i : ℕ) :
    bounded (i + 1) → (i : ℤ) + 2 ≤ s → ∀ t ∈ highTerms s i, Mz i < 5 * (t.2 - s) := by
  intro B _ t ht
  have Bi : bounded i := countBoundedLe (Nat.le_succ i) B
  obtain ⟨Er, R1, _, Rs⟩ := countLength (i + 1) i B (Nat.lt_succ_self i)
  have N := (countStep i Rs).1
  obtain ⟨_, F⟩ := countPlusMinusLow _ _ N
  obtain ⟨_, P, _⟩ := countNextFacts _ _ N
  have Lq := (lenQ i B).1
  have eM : (rd i).M = Mz i := rfl
  have CS := countCSmall i Bi
  have CA : -(cpos i) ≤ |cpos i| := neg_le_abs _
  have MB := lenM i Bi
  have EC := (coordCStep i Rs).2
  unfold bpos at EC
  unfold highTerms at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have h1 := F u hu
    have h2 : rdL (rd i) = (rd i).p - rdQ (rd i) := rfl
    change Mz i < 5 * (u.2 + (s + cpos (i + 1)) - s)
    rcases countJ (rd (i + 1)) with J | J <;> rw [J] at EC <;> omega
  · unfold headTerms at ht
    split_ifs at ht with Ea
    · exact absurd ht List.not_mem_nil
    · have Ea' : (rd i).aux = false := by simpa using Ea
      have K1 := (lenKRange i Bi Ea').1
      have Eq : rdQ (rd i) = rlen i + Kz i - 1 := countRdQ _ _ Er Ea'
      dsimp only at ht
      have eb : bpos i = cpos i + rlen i := rfl
      rw [Eq, eb] at ht
      have A1 : Mz i < 5 * (cpos i + rlen i - 1 + 3 * (rlen i + Kz i - 1) / 2) ∧
          0 ≤ Kz i + 2 := by omega
      rcases List.mem_cons.mp ht with rfl | ht
      · dsimp only
        omega
      rcases List.mem_cons.mp ht with rfl | ht
      · dsimp only
        omega
      rw [List.mem_singleton] at ht
      subst ht
      dsimp only
      omega

private theorem countSumDivide (k : ℤ) (l : List Term) (Hk : 0 ≤ k) (H : ∀ t ∈ l, k ≤ t.2) :
    pow2 k ∣ termsSum l := by
  induction l with
  | nil => exact dvd_zero _
  | cons t l ih =>
    obtain ⟨sg, e⟩ := t
    have He : k ≤ e := H _ List.mem_cons_self
    rw [countSumCons]
    refine dvd_add ?_ (ih fun t ht ↦ H t (List.mem_cons_of_mem _ ht))
    have D := countPow2Dvd Hk He
    cases sg
    · rw [countValFalse]
      exact D.neg_right
    · exact D

private theorem countBposGe (i : ℕ) (H : reading (i + 1) ≠ none) : 1 - (i : ℤ) ≤ bpos i := by
  have R := (countR i H).2
  have C := countCposGe i (countPrev i H)
  unfold bpos
  omega

theorem countHighSum (s : ℤ) (i : ℕ) :
    reading (i + 1) ≠ none → (i : ℤ) + 2 ≤ s →
      termsOk (highTerms s i) ∧ termsSum (highTerms s i) = Gstar s i := by
  intro Rs Hs
  have N := (countStep i Rs).1
  obtain ⟨L0', F⟩ := countPlusMinusLow _ _ N
  have CG := countCposGe (i + 1) Rs
  have Sh : 0 ≤ s + cpos (i + 1) := by omega
  have F0 : termsOk (plusTerms (rd i) (rd (i + 1)) ++ minusTerms (rd i)) := by
    intro t ht
    have := F t ht
    omega
  have Q0 : 0 ≤ rdQ (rd i) := countSegLenNonneg _ (countReadSegsOk _)
  have TS : termsSum (plusTerms (rd i) (rd (i + 1)) ++ minusTerms (rd i))
      = topPlus (rd i) (rd (i + 1)) - topMinus (rd i) := by
    rw [countSumAppend, sub_eq_add_neg]
    congr 1
    · unfold plusTerms topPlus
      cases (rd i).h <;> dsimp only
      · split_ifs <;> simp only [countSumCons, countSumNil, countValTrue, countValFalse] <;> ring
      · simp only [countSumCons, countSumNil, countValTrue, add_zero]
      · simp only [countSumCons, countSumNil, countValTrue, add_zero]
    · have l0 : 0 ≤ rdL (rd i) := L0'.le
      unfold minusTerms topMinus
      cases (rd i).h <;> dsimp only
      · rw [countSumNil, neg_zero]
      · simp only [countSumCons, countSumNil, countValFalse]
        rw [countPow2Add l0 (by omega), countPow2Add l0 (by omega),
          show pow2 2 = 4 from rfl, show pow2 3 = 8 from rfl]
        ring
      · simp only [countSumCons, countSumNil, countValFalse]
        rw [countPow2Add l0 (by omega), show pow2 2 = 4 from rfl]
        ring
  have HH : termsOk (headTerms s i) ∧ termsSum (headTerms s i) = -headTerm s i := by
    unfold headTerms
    split_ifs with Ea
    · unfold headTerm
      rw [ite_eq_left Ea, countSumNil, neg_zero]
      exact ⟨fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
    · have Ea' : (rd i).aux = false := by simpa using Ea
      have C13 := coord13 s i Rs Ea' Hs
      dsimp only at C13 ⊢
      have BG := countBposGe i Rs
      have P0 : 0 ≤ s + (bpos i - 1 + 3 * rdQ (rd i) / 2) := by omega
      have K1 : 1 ≤ Kz i :=
        (coordXScale (rd i) Ea' (countStartPos _ (countStartOk i (countPrev i Rs)))).2.2
      have eK : stK (rd i) = Kz i := rfl
      rw [eK] at C13
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · dsimp only
          omega
        rcases List.mem_cons.mp ht with rfl | ht
        · dsimp only
          omega
        rw [List.mem_singleton] at ht
        subst ht
        dsimp only
        omega
      · rw [C13]
        have e : s + (bpos i - 1 + 3 * rdQ (rd i) / 2 + Kz i + 2)
            = s + (bpos i - 1 + 3 * rdQ (rd i) / 2) + Kz i + 2 := by ring
        rw [e]
        simp only [countSumCons, countSumNil, countValTrue, countValFalse]
        rw [countPow2Succ P0]
        ring
  refine ⟨?_, ?_⟩
  · intro t ht
    unfold highTerms at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact countShiftOk Sh F0 t ht
    · exact HH.1 t ht
  · unfold highTerms
    rw [countSumAppend, countShiftSum Sh F0, TS, HH.2]
    unfold Gstar Tplus Tminus
    ring

theorem countHighLow (s : ℤ) (i l : ℕ) :
    bounded (i + 1) → (i : ℤ) + 2 ≤ s → l ≤ i → pow2 (s + bpos l) ∣ Gstar s i := by
  intro B Hs Hl
  have Rs := (countLength (i + 1) i B (Nat.lt_succ_self i)).2.2.2
  obtain ⟨_, _, RL, Rsl⟩ := countLength (i + 1) l B (by omega)
  rw [← (countHighSum s i Rs Hs).2]
  have BG := countBposGe l Rsl
  refine countSumDivide _ _ (by omega) ?_
  intro t ht
  have h1 := countHighPos s i B Hs t ht
  have Bl : bounded l := countBoundedLe (by omega) B
  have Bi : bounded i := countBoundedLe (Nat.le_succ i) B
  have CS := countCSmall l Bl
  have CA : cpos l ≤ |cpos l| := le_abs_self _
  have h2 := countMMono Bi Hl
  have h3 := lenM l Bl
  unfold bpos
  omega

private theorem countVterms (base c : ℤ) (l : List Segment) (Hb : 0 ≤ base)
    (Hc : c = 1 ∨ c = 3) (H : ∀ s ∈ l, 2 ≤ s.1) :
    termsOk (vTerms base c l) ∧ termsSum (vTerms base c l) = -segWeight base c l := by
  induction l generalizing c with
  | nil => exact ⟨fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
  | cons s l ih =>
    have Hl : ∀ x ∈ l, 2 ≤ x.1 := fun x hx ↦ H x (List.mem_cons_of_mem _ hx)
    have Hd := H s List.mem_cons_self
    obtain ⟨O, S⟩ := ih 1 (Or.inl rfl) Hl
    have K := (countSegK s Hd).1
    have P0 : 0 ≤ base + 3 * segLen (s :: l) / 2 := by
      have := countSegLenNonneg l Hl
      rw [countSegLenCons]
      omega
    have E : pow2 (base + 3 * segLen (s :: l) / 2 + segK s + 2)
        = pow2 (segK s + 2) * pow2 (base + 3 * segLen (s :: l) / 2) := by
      rw [← countPow2Add (by omega) P0]
      congr 1
      ring
    have ew : segWeight base c (s :: l)
        = (pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2)
          + segWeight base 1 l := rfl
    have ev : vTerms base c (s :: l)
        = (false, base + 3 * segLen (s :: l) / 2 + segK s + 2) ::
          (if c = 3 then
              [(true, base + 3 * segLen (s :: l) / 2),
                (true, base + 3 * segLen (s :: l) / 2 + 1)]
            else [(true, base + 3 * segLen (s :: l) / 2)]) ++ vTerms base 1 l := rfl
    rw [ew, ev]
    rcases Hc with rfl | rfl
    · rw [ite_eq_right (by omega)]
      simp only [List.cons_append, List.nil_append]
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · dsimp only
          omega
        rcases List.mem_cons.mp ht with rfl | ht
        · exact P0
        exact O t ht
      · rw [countSumCons, countSumCons, S, countValFalse, countValTrue, E]
        ring
    · rw [ite_eq_left rfl]
      simp only [List.cons_append, List.nil_append]
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · dsimp only
          omega
        rcases List.mem_cons.mp ht with rfl | ht
        · exact P0
        rcases List.mem_cons.mp ht with rfl | ht
        · dsimp only
          omega
        exact O t ht
      · rw [countSumCons, countSumCons, countSumCons, S, countValFalse, countValTrue,
          countValTrue, E, countPow2Succ P0]
        ring

private theorem countVc (z : ReadingStart) : vc z = 1 ∨ vc z = 3 := by
  unfold vc
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem countVtermsSum (s : ℤ) (i : ℕ) :
    reading (i + 1) ≠ none → (i : ℤ) + 2 ≤ s →
      termsOk (vtermsAt s i) ∧ termsSum (vtermsAt s i) = -Vt s i := by
  intro Rs Hs
  have := countBposGe i Rs
  unfold vtermsAt Vt
  exact countVterms _ _ _ (by omega) (countVc _) (countVsegsOk _)

theorem count23 (s : ℤ) (n i : ℕ) :
    bounded n → i < n → (n : ℤ) + 2 ≤ s →
      Wv s n i % pow2 (s + bpos i) = Zs s i % pow2 (s + bpos i) ∧
        Wv s n (i + 1) =
          pow2 (s + bpos i) * (Wv s n i / pow2 (s + bpos i))
            + dlt i * pow2 (s + cpos (i + 1)) - Vt s i := by
  intro B Hi Hs
  have Rs := (countLength n i B Hi).2.2.2
  have BG := countBposGe i Rs
  have PM := countPow2Pos (show 0 ≤ s + bpos i by omega)
  have D : pow2 (s + bpos i) ∣ zsum (Gstar s) n - zsum (Gstar s) i := by
    refine countZsumDvd _ _ (by omega) ?_
    intro l h1 h2
    exact countHighLow s l i (countBoundedLe (by omega) B) (by omega) h1
  obtain ⟨d, D⟩ := D
  have EW : Wv s n i = Zs s i + pow2 (s + bpos i) * d := by
    unfold Wv
    omega
  refine ⟨?_, ?_⟩
  · rw [EW, Int.add_mul_emod_self_left]
  · rw [EW, Int.add_mul_ediv_left _ _ PM.ne']
    have C := coord11 s i Rs (by omega)
    unfold Wv
    rw [countZsumSucc, C]
    linear_combination D

private def countA (i : ℕ) : ℤ := 1020 * pow2 (max 0 ((i : ℤ) - 100))

private theorem countAGe (i : ℕ) : 1020 ≤ countA i := by
  have := countPow2Pos (le_max_left 0 ((i : ℤ) - 100))
  unfold countA
  omega

private theorem countADouble (i : ℕ) (H : 100 ≤ i) : countA (i + 1) = 2 * countA i := by
  have e : max 0 (((i + 1 : ℕ) : ℤ) - 100) = max 0 ((i : ℤ) - 100) + 1 := by omega
  unfold countA
  rw [e, countPow2Succ (le_max_left _ _)]
  ring

private theorem countALow (i : ℕ) (H : i ≤ 100) : countA i = 1020 := by
  have e : max 0 ((i : ℤ) - 100) = 0 := by omega
  unfold countA
  rw [e]
  rfl

private theorem countOmegaA (i : ℕ) : bounded i → omegaLe (xz i) (countA i - 20).toNat := by
  induction i with
  | zero =>
    intro B
    rw [countALow 0 (by omega)]
    exact initOmega 0 (rd 0) (by omega) (countRd 0 (countReading B le_rfl))
  | succ i ih =>
    intro B
    rcases le_or_gt (i + 1) 100 with H | H
    · rw [countALow _ H]
      exact initOmega (i + 1) (rd (i + 1)) H (countRd _ (countReading B le_rfl))
    · have Bi : bounded i := countBoundedLe (Nat.le_succ i) B
      have N := (countStep i (countReading B le_rfl)).1
      refine countOmegaWeaken (count22 _ _ _ N (ih Bi)) ?_
      have h1 := countADouble i (by omega)
      have h2 := countAGe i
      omega

theorem countOmegaX (i : ℕ) :
    bounded i → omegaLe (xz i) (1020 * pow2 (max 0 ((i : ℤ) - 100)) - 20).toNat :=
  countOmegaA i

private theorem countZsumA (n : ℕ) :
    (n ≤ 100 → zsum countA (n + 1) = 1020 * ((n : ℤ) + 1)) ∧
      (100 ≤ n → zsum countA (n + 1) = 1020 * (99 + 2 * pow2 ((n : ℤ) - 100))) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
    rw [countZsumSucc, countZsumZero, countALow 0 (by omega)]
    rfl
  | succ n ih =>
    obtain ⟨IH1, IH2⟩ := ih
    constructor
    · intro H
      rw [countZsumSucc, IH1 (by omega), countALow _ H]
      push_cast
      ring
    · intro H
      rw [countZsumSucc]
      rcases le_or_gt 100 n with L | L
      · have e : (((n + 1 : ℕ)) : ℤ) - 100 = ((n : ℤ) - 100) + 1 := by omega
        have e2 : max 0 ((n : ℤ) - 100) = (n : ℤ) - 100 := by omega
        rw [IH2 L, countADouble n L, e, countPow2Succ (by omega)]
        unfold countA
        rw [e2]
        ring
      · have h99 : n = 99 := by omega
        subst h99
        rw [IH1 (by omega), countALow _ (by omega)]
        rfl

private theorem countBnGe (n : ℕ) : 100000000 ≤ Bn n := by
  have := countPow2Pos (le_max_left 0 ((n : ℤ) - 100))
  unfold Bn
  omega

private theorem countTotal (n : ℕ) : zsum countA (n + 1) * 100 < Bn n := by
  obtain ⟨H1, H2⟩ := countZsumA n
  unfold Bn
  rcases le_or_gt n 100 with L | L
  · have e : max 0 ((n : ℤ) - 100) = 0 := by omega
    rw [H1 L, e, show pow2 0 = 1 from rfl]
    omega
  · have e : max 0 ((n : ℤ) - 100) = (n : ℤ) - 100 := by omega
    have := countPow2Pos (show 0 ≤ (n : ℤ) - 100 by omega)
    rw [H2 (by omega), e]
    omega

theorem countOmegaTotal (n : ℕ) :
    zsum (fun i ↦ 1020 * pow2 (max 0 ((i : ℤ) - 100))) (n + 1) * 100 < Bn n :=
  countTotal n

private theorem countPosTerms (p : ℕ) : ∀ (sg : Bool) (k : ℤ), 0 ≤ k →
    termsOk (posTerms sg p k) ∧
      termsSum (posTerms sg p k) = (if sg then (p : ℤ) else -(p : ℤ)) * pow2 k ∧
      ((posTerms sg p k).length : ℤ) = ones p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro sg k Hk
    by_cases h0 : p = 0
    · rw [posTerms, ite_eq_left h0]
      subst h0
      refine ⟨fun _ h ↦ absurd h List.not_mem_nil, ?_, ?_⟩
      · simp [countSumNil]
      · rw [Nat.cast_zero, countOnesZero]
        rfl
    obtain ⟨O, S, L⟩ := ih (p / 2) (by omega) sg (k + 1) (by omega)
    by_cases h1 : p % 2 = 0
    · rw [posTerms, ite_eq_right h0, ite_eq_left h1]
      have ep : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) := by omega
      refine ⟨O, ?_, ?_⟩
      · rw [S, countPow2Succ Hk, ep]
        cases sg
        · simp only [Bool.false_eq_true, ite_false]
          ring
        · simp only [ite_true]
          ring
      · rw [L, ep, countOnesTwoMul]
    · rw [posTerms, ite_eq_right h0, ite_eq_right h1]
      have ep : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Hk
        · exact O t ht
      · rw [countSumCons, S, countPow2Succ Hk]
        cases sg
        · simp only [Bool.false_eq_true, ite_false, countValFalse]
          rw [ep]
          ring
        · simp only [ite_true, countValTrue]
          rw [ep]
          ring
      · rw [List.length_cons, Nat.cast_add, L, ep, countOnesOdd (Int.natCast_nonneg _),
          Nat.cast_one]

private theorem countBinTerms (sg : Bool) (a : ℤ) :
    termsOk (binTerms sg a) ∧
      termsSum (binTerms sg a) = (if sg then |a| else -|a|) ∧
      ((binTerms sg a).length : ℤ) = ones |a| := by
  unfold binTerms
  obtain ⟨O, S, L⟩ := countPosTerms a.natAbs sg 0 le_rfl
  rw [show pow2 0 = 1 from rfl, mul_one] at S
  rw [Int.natCast_natAbs] at S L
  exact ⟨O, S, L⟩

private theorem countLowTerms (s : ℤ) (i : ℕ) (Rs : reading (i + 1) ≠ none)
    (Hs : (i : ℤ) + 2 ≤ s) :
    termsOk (lowTerms s i) ∧
      termsSum (lowTerms s i)
        = -(Zs s i % pow2 (s + bpos i)) + dlt i * pow2 (s + cpos (i + 1)) := by
  have BG := countBposGe i Rs
  have CG := countCposGe (i + 1) Rs
  have M : 0 ≤ Zs s i % pow2 (s + bpos i) :=
    Int.emod_nonneg _ (countPow2Pos (by omega)).ne'
  have Sh : 0 ≤ s + cpos (i + 1) := by omega
  unfold lowTerms
  obtain ⟨O1, S1, _⟩ := countBinTerms false (Zs s i % pow2 (s + bpos i))
  obtain ⟨O2, S2, _⟩ := countBinTerms (decide (0 ≤ dlt i)) (dlt i)
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact O1 t ht
    · exact countShiftOk Sh O2 t ht
  · rw [countSumAppend, countShiftSum Sh O2, S1, S2, ite_eq_right Bool.false_ne_true,
      abs_of_nonneg M]
    congr 2
    rcases le_or_gt 0 (dlt i) with h | h
    · rw [ite_eq_left (decide_eq_true h), abs_of_nonneg h]
    · rw [ite_eq_right (by simpa using h), abs_of_neg h, neg_neg]

private theorem countFlatSum (f : ℕ → List Term) (g : ℕ → ℤ) (n : ℕ)
    (H : ∀ l, l < n → termsOk (f l) ∧ termsSum (f l) = g l) :
    termsOk ((List.range n).flatMap f) ∧ termsSum ((List.range n).flatMap f) = zsum g n := by
  induction n with
  | zero => exact ⟨fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    obtain ⟨O, S⟩ := ih fun l hl ↦ H l (by omega)
    obtain ⟨O', S'⟩ := H n (Nat.lt_succ_self n)
    constructor
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact O t ht
      · exact O' t ht
    · rw [countSumAppend, countZsumSucc, S, S']

theorem countWSum (s : ℤ) (n i : ℕ) (l0 : List Term) :
    bounded n → i ≤ n → (n : ℤ) + 2 ≤ s → x0Rep l0 →
      termsOk (WTerms s n i l0) ∧ termsSum (WTerms s n i l0) = Wv s n i := by
  intro B Hi Hs X0
  obtain ⟨_, F0, S0⟩ := X0
  have O0 : termsOk l0 := fun t ht ↦ (F0 t ht).1
  have S0' : 0 ≤ s := by omega
  obtain ⟨HO, HS⟩ := countFlatSum (highTerms s) (Gstar s) n fun l hl ↦
    countHighSum s l (countLength n l B hl).2.2.2 (by omega)
  obtain ⟨TO, TS⟩ := countFlatSum (stepTerms s) (fun l ↦ Wv s n (l + 1) - Wv s n l) i (by
    intro l hl
    have Ln : l < n := by omega
    have Rs := (countLength n l B Ln).2.2.2
    have Ls : (l : ℤ) + 2 ≤ s := by omega
    obtain ⟨LO, LS⟩ := countLowTerms s l Rs Ls
    obtain ⟨VO, VS⟩ := countVtermsSum s l Rs Ls
    unfold stepTerms
    constructor
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact LO t ht
      · exact VO t ht
    · obtain ⟨M, E⟩ := count23 s n l B Ln Hs
      have D := Int.emod_add_mul_ediv (Wv s n l) (pow2 (s + bpos l))
      rw [countSumAppend, LS, VS, E, ← M]
      linear_combination -D)
  have Tel : ∀ k, zsum (fun l ↦ Wv s n (l + 1) - Wv s n l) k = Wv s n k - Wv s n 0 := by
    intro k
    induction k with
    | zero => rw [countZsumZero, sub_self]
    | succ k ih =>
      rw [countZsumSucc, ih]
      ring
  unfold WTerms GTerms
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact countShiftOk S0' O0 t ht
      · exact HO t ht
    · exact TO t ht
  · have E0 : Wv s n 0 = stX (rd 0) * pow2 s + zsum (Gstar s) n := by
      have c0 : cpos 0 = 0 := rfl
      unfold Wv Zs
      rw [c0, add_zero, countZsumZero]
      ring
    rw [countSumAppend, countSumAppend, countShiftSum S0' O0, HS, TS, Tel, S0, E0]
    ring

private theorem countVLength (base c : ℤ) (l : List Segment) (Hc : c = 1 ∨ c = 3) :
    (vTerms base c l).length ≤ 2 * l.length + 1 := by
  have L : ∀ m : List Segment, (vTerms base 1 m).length ≤ 2 * m.length := by
    intro m
    induction m with
    | nil => exact le_rfl
    | cons a m ih =>
      rw [vTerms]
      simp only [ite_eq_right (show ¬(1 : ℤ) = 3 by omega), List.cons_append, List.nil_append,
        List.length_cons]
      omega
  rcases Hc with rfl | rfl
  · have := L l
    omega
  · cases l with
    | nil => exact Nat.zero_le _
    | cons a l =>
      rw [vTerms]
      simp only [ite_true, List.cons_append, List.nil_append, List.length_cons]
      have := L l
      omega

private theorem countFlatLen (f : ℕ → List Term) (n : ℕ) :
    (((List.range n).flatMap f).length : ℤ) = zsum (fun l ↦ ((f l).length : ℤ)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, Nat.cast_add, ih, countZsumSucc]

private theorem countHighLen (s : ℤ) (i : ℕ) : (highTerms s i).length ≤ 7 := by
  have h1 : (plusTerms (rd i) (rd (i + 1))).length ≤ 2 := by
    unfold plusTerms
    split
    · split_ifs <;> simp
    · simp
  have h2 : (minusTerms (rd i)).length ≤ 2 := by
    unfold minusTerms
    split <;> simp
  have h3 : (headTerms s i).length ≤ 3 := by
    unfold headTerms
    split_ifs <;> simp
  unfold highTerms shiftTerms
  rw [List.length_append, List.length_map, List.length_append]
  omega

private theorem countReadingOmega (n i : ℕ) (B : bounded n) (Hi : i < n) :
    ones (xz i % pow2 (rlen i)) ≤ countA i - 18 ∧ ((vsegs (rd i)).length : ℤ) ≤ countA i - 19 := by
  obtain ⟨Er, _, _, Rs⟩ := countLength n i B Hi
  have Bi : bounded i := countBoundedLe (by omega) B
  have So := countStartOk i (countPrev i Rs)
  obtain ⟨O, L⟩ := count51Read _ _ _ So Er (countOmegaA i Bi)
  have h1 := countAGe i
  have h2 := countVsegsLen (rd i)
  unfold xz
  omega

private theorem countStepLen (s : ℤ) (n i : ℕ) (B : bounded n) (Hi : i < n)
    (Hs : (n : ℤ) + 2 ≤ s) : ((stepTerms s i).length : ℤ) ≤ 3 * countA i := by
  obtain ⟨O, L⟩ := countReadingOmega n i B Hi
  obtain ⟨_, R1, _, Rs⟩ := countLength n i B Hi
  have CG := countCposGe i (countPrev i Rs)
  unfold stepTerms lowTerms vtermsAt shiftTerms
  rw [List.length_append, List.length_append, List.length_map, Nat.cast_add, Nat.cast_add]
  rw [(countBinTerms _ _).2.2, (countBinTerms _ _).2.2]
  have L3 := countVLength (s + bpos i - 1) (vc (rd i)) (vsegs (rd i)) (countVc _)
  have Pr := countPow2Pos (show 0 ≤ rlen i by omega)
  have Sc : 0 ≤ s + cpos i := by omega
  have Xp : 0 < stX (rd i) := by
    obtain ⟨_, _, _, X, _⟩ := countAX (rd i) (countStartOk i (countPrev i Rs))
    exact X
  have Xm : 0 ≤ xz i % pow2 (rlen i) := Int.emod_nonneg _ Pr.ne'
  have M : Zs s i % pow2 (s + bpos i) = pow2 (s + cpos i) * (xz i % pow2 (rlen i)) := by
    unfold Zs xz bpos
    rw [← add_assoc, countPow2Add Sc (by omega)]
    exact Int.mul_emod_mul_of_pos _ _ (countPow2Pos Sc)
  have M0 : 0 ≤ pow2 (s + cpos i) * (xz i % pow2 (rlen i)) :=
    mul_nonneg (countPow2Nonneg _) Xm
  rw [M, abs_of_nonneg M0, countOnesPow2Mul Sc Xm]
  have D : ones |dlt i| ≤ 2 := by
    have E := (coordEta _ _ (countStep i Rs).1).1
    have h3 : -3 ≤ dlt i ∧ dlt i ≤ 3 := by
      unfold dlt retDelta
      split
      · split
        · rcases E with E | E <;> rw [E] <;> omega
        · omega
      · rcases E with E | E <;> rw [E] <;> omega
    have h4 : |dlt i| < pow2 2 := by
      rw [show pow2 2 = 4 from rfl, abs_lt]
      omega
    exact countOnesLt (by omega) (abs_nonneg _) h4
  have := countAGe i
  omega

theorem countWLength (s : ℤ) (n i : ℕ) (l0 : List Term) :
    bounded n → i ≤ n → (n : ℤ) + 2 ≤ s → x0Rep l0 →
      ((WTerms s n i l0).length : ℤ) < Bn n := by
  intro B Hi Hs X0
  obtain ⟨L0', _, _⟩ := X0
  unfold WTerms GTerms
  rw [List.length_append, List.length_append, Nat.cast_add, Nat.cast_add, countFlatLen,
    countFlatLen]
  have H : zsum (fun l ↦ ((highTerms s l).length : ℤ)) n ≤ zsum countA n := by
    refine countZsumLe _ _ _ fun l _ ↦ ?_
    have h1 := countHighLen s l
    have h2 := countAGe l
    omega
  have T : zsum (fun l ↦ ((stepTerms s l).length : ℤ)) i ≤ zsum (fun l ↦ 3 * countA l) i :=
    countZsumLe _ _ _ fun l hl ↦ countStepLen s n l B (by omega) Hs
  rw [countZsumScale] at T
  have A0 : ∀ l, 0 ≤ countA l := fun l ↦ le_trans (by omega) (countAGe l)
  have h1 := countZsumMono countA A0 Hi
  have h2 := countZsumMono countA A0 (Nat.le_succ n)
  have h3 := countTotal n
  have h4 := countBnGe n
  have h5 : (shiftTerms s l0).length = l0.length := List.length_map _
  rw [Nat.succ_eq_add_one] at h2
  omega

private theorem countWeight (base c T : ℤ) (l : List Segment) (Hb : 0 ≤ base)
    (Hc : 1 ≤ c ∧ c ≤ 3) (H : ∀ s ∈ l, 2 ≤ s.1) :
    0 ≤ segWeight base c l ∧ piT T (segWeight base c l) ≤ segOverlap base T l := by
  induction l generalizing c with
  | nil =>
    have e : segWeight base c [] = 0 := rfl
    have e2 : segOverlap base T [] = 0 := rfl
    rw [e, e2]
    refine ⟨le_rfl, ?_⟩
    unfold piT
    split
    · exact le_rfl
    · rw [Int.zero_emod, countOnesZero]
  | cons s l ih =>
    have Hl : ∀ x ∈ l, 2 ≤ x.1 := fun x hx ↦ H x (List.mem_cons_of_mem _ hx)
    have Hd := H s List.mem_cons_self
    obtain ⟨N, P1⟩ := ih 1 (by omega) Hl
    have K := (countSegK s Hd).1
    have P0 : 0 ≤ base + 3 * segLen (s :: l) / 2 := by
      have := countSegLenNonneg l Hl
      rw [countSegLenCons]
      omega
    have ew : segWeight base c (s :: l)
        = (pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2)
          + segWeight base 1 l := rfl
    have eo : segOverlap base T (s :: l)
        = max 0 (min (base + 3 * segLen (s :: l) / 2 + segK s + 2) T
            - (base + 3 * segLen (s :: l) / 2)) + segOverlap base T l := rfl
    rw [ew, eo]
    have E8 : 8 ≤ pow2 (segK s + 2) := by
      rw [show (8 : ℤ) = pow2 3 from rfl]
      exact countPow2Mono (by omega)
    have PP := countPow2Pos P0
    refine ⟨add_nonneg (mul_nonneg (by omega) PP.le) N, ?_⟩
    have A := countPiAdd T ((pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2))
      (segWeight base 1 l)
    have F : piT T ((pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2))
        ≤ max 0 (min (base + 3 * segLen (s :: l) / 2 + segK s + 2) T
          - (base + 3 * segLen (s :: l) / 2)) := by
      rw [mul_comm, countPiShift T _ P0]
      rcases le_or_gt (T - (base + 3 * segLen (s :: l) / 2)) 0 with L | L
      · rw [countPiLow _ L]
        exact le_max_left _ _
      · have U1 := countPiLe (pow2 (segK s + 2) - c) L.le
        have U2 := countPiOnes (T - (base + 3 * segLen (s :: l) / 2))
          (show 0 ≤ pow2 (segK s + 2) - c by omega)
        have U3 := countOnesLt (g := segK s + 2) (x := pow2 (segK s + 2) - c)
          (by omega) (by omega) (by omega)
        omega
    omega

private theorem countOverlapShift (base t c : ℤ) (l : List Segment) :
    segOverlap (base + c) (t + c) l = segOverlap base t l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [segOverlap]
    rw [ih]
    omega

private theorem countV (s : ℤ) (n i : ℕ) (T : ℤ) (B : bounded n) (Hi : i < n)
    (Hs : (n : ℤ) + 2 ≤ s) :
    ∃ X, piT T (Vt s i) ≤ X ∧ X - 2 * ((vsegs (rd i)).length : ℤ) ≤ rlen i ∧
      3 * (X - 2 * ((vsegs (rd i)).length : ℤ)) ≤ 2 * max 0 (T - s - cpos i - rlen i + 1) := by
  obtain ⟨Er, _, _, Rs⟩ := countLength n i B Hi
  have N := (countStep i Rs).1
  obtain ⟨_, C2, C3⟩ := coord15 _ _ _ (T - (s + cpos i)) N Er
  have BG := countBposGe i Rs
  refine ⟨segOverlap (rlen i - 1) (T - (s + cpos i)) (vsegs (rd i)), ?_, C2, ?_⟩
  · unfold Vt
    have Hc : 1 ≤ vc (rd i) ∧ vc (rd i) ≤ 3 := by
      rcases countVc (rd i) with h | h <;> omega
    have W := (countWeight (s + bpos i - 1) (vc (rd i)) T (vsegs (rd i)) (by omega) Hc
      (countVsegsOk _)).2
    have e1 : rlen i - 1 + (s + cpos i) = s + bpos i - 1 := by
      unfold bpos
      ring
    have e2 : T - (s + cpos i) + (s + cpos i) = T := by ring
    rw [← countOverlapShift (rlen i - 1) (T - (s + cpos i)) (s + cpos i), e1, e2]
    exact W
  · have e : T - s - cpos i - rlen i + 1 = T - (s + cpos i) - rlen i + 1 := by ring
    rw [e]
    exact C3

private theorem countPosB (i : ℕ) (H : reading i ≠ none) :
    posB i = (stR (rd i)).map (cpos i + ·) := by
  unfold posB
  rw [(coordPos i H).1, countRd i H]

private theorem countWTop (s : ℤ) (n i : ℕ) (t : ℤ) (B : bounded n) (Hi : i ≤ n)
    (Hs : (n : ℤ) + 2 ≤ s) (R : reaches i t) : piT (t + s) (Wv s n i) ≤ countA i - 18 := by
  have Bi : bounded i := countBoundedLe Hi B
  have Ri := countReading B Hi
  have So := countStartOk i Ri
  have CG := countCposGe i Ri
  have Om : omegaLe (stX (rd i)) (countA i - 20).toNat := countOmegaA i Bi
  have AG := countAGe i
  have Sc : 0 ≤ s + cpos i := by omega
  have Xp : 0 < stX (rd i) := by
    obtain ⟨_, _, _, X, _⟩ := countAX (rd i) So
    exact X
  have Rb : ∀ r, stR (rd i) = some r → t ≤ cpos i + r := by
    intro r Er
    refine R _ ?_
    rw [countPosB i Ri, Er, Option.map_some]
  have E : piT (t + s) (Wv s n i) = piT (t - cpos i) (stX (rd i)) := by
    have EZ : piT (t + s) (Zs s i) = piT (t - cpos i) (stX (rd i)) := by
      unfold Zs
      rw [countPiShift _ _ Sc, show t + s - (s + cpos i) = t - cpos i by ring]
    rw [← EZ]
    rcases Nat.eq_or_lt_of_le Hi with h | Ln
    · subst h
      congr 1
      unfold Wv
      ring
    · obtain ⟨Er, _, _, Rs⟩ := countLength n i B Ln
      have h1 := Rb _ Er
      have h2 := countBposGe i Rs
      have M := (count23 s n i B Ln Hs).1
      have L : t + s ≤ s + bpos i := by
        unfold bpos
        omega
      rw [← countPiMod (Wv s n i) L, M, countPiMod _ L]
  rw [E]
  cases Er : stR (rd i) with
  | some r =>
    have h1 := Rb r Er
    obtain ⟨_, _, _, _, _, _, R1, _⟩ := countReadX _ _ So Er
    have O := (count51Read _ _ _ So Er Om).1
    have M := countPiMono (stX (rd i)) (show t - cpos i ≤ r by omega)
    rw [countPiEq (t := r) _ (by omega)] at M
    omega
  | none =>
    rcases le_or_gt (t - cpos i) 0 with L | L
    · rw [countPiLow _ L]
      omega
    · have O := count51Prefix _ _ (t - cpos i) So Er Om L.le
      rw [countPiEq _ L.le]
      omega

private theorem countPiQuot (T b j d Q : ℤ) (Hj : 0 ≤ j ∧ j ≤ b)
    (Hd : -pow2 j ≤ d ∧ d < pow2 j) :
    piT T (pow2 b * Q) ≤ piT T (pow2 b * Q + d * pow2 (b - j)) + 1 := by
  have Pb := countPow2Pos (show 0 ≤ b by omega)
  have Pc := countPow2Pos (show 0 ≤ b - j by omega)
  have Eb : pow2 b = pow2 j * pow2 (b - j) := by
    rw [← countPow2Add Hj.1 (by omega)]
    congr 1
    ring
  rcases le_or_gt T b with L | L
  · have e : piT T (pow2 b * Q) = 0 := by
      rw [countPiShift _ _ (by omega)]
      exact countPiLow _ (by omega)
    have := countPiNonneg T (pow2 b * Q + d * pow2 (b - j))
    omega
  · have U : piT (T - b) ((pow2 b * Q + d * pow2 (b - j)) / pow2 b)
        ≤ piT T (pow2 b * Q + d * pow2 (b - j)) := by
      have h := countPiSplit (pow2 b * Q + d * pow2 (b - j)) (show 0 ≤ b by omega)
        (show 0 ≤ T - b by omega)
      rw [show b + (T - b) = T by ring] at h
      have := countPiNonneg b (pow2 b * Q + d * pow2 (b - j))
      omega
    rw [countPiShift _ _ (show 0 ≤ b by omega)]
    have h1 : d * pow2 (b - j) < pow2 b := by
      rw [Eb]
      exact mul_lt_mul_of_pos_right Hd.2 Pc
    have h2 : -pow2 b ≤ d * pow2 (b - j) := by
      rw [Eb, ← neg_mul]
      exact mul_le_mul_of_nonneg_right Hd.1 Pc.le
    rw [add_comm (pow2 b * Q)] at U ⊢
    rw [Int.add_mul_ediv_left _ _ Pb.ne'] at U
    rcases le_or_gt 0 d with D | D
    · rw [Int.ediv_eq_zero_of_lt (mul_nonneg D Pc.le) h1, zero_add] at U
      omega
    · have h3 : d * pow2 (b - j) < 0 := mul_neg_of_neg_of_pos D Pc
      have e : d * pow2 (b - j) / pow2 b = -1 := by
        have e1 : d * pow2 (b - j) = (d * pow2 (b - j) + pow2 b) + pow2 b * (-1) := by ring
        conv_lhs => rw [e1]
        rw [Int.add_mul_ediv_left _ _ Pb.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
          zero_add]
      rw [e] at U
      have A := countPiAdd (T - b) (-1 + Q) 1
      rw [show -1 + Q + 1 = Q by ring] at A
      have O := countPiOnes (T - b) (show (0 : ℤ) ≤ 1 by omega)
      rw [countOnesOne] at O
      omega

private theorem countWStep (s : ℤ) (n i : ℕ) (T : ℤ) (B : bounded n) (Hi : i < n)
    (Hs : (n : ℤ) + 2 ≤ s) :
    piT T (Wv s n i) ≤ piT T (Wv s n (i + 1)) + (countA i - 17) + piT T (Vt s i) := by
  obtain ⟨_, R1, _, Rs⟩ := countLength n i B Hi
  have O := (countReadingOmega n i B Hi).1
  obtain ⟨M, E⟩ := count23 s n i B Hi Hs
  have N := (countStep i Rs).1
  have Dl : -pow2 (stJ (rd (i + 1))) ≤ dlt i ∧ dlt i < pow2 (stJ (rd (i + 1))) := coord12 _ _ N
  have EC := (coordCStep i Rs).2
  have CG := countCposGe i (countPrev i Rs)
  have CG' := countCposGe (i + 1) Rs
  have BG := countBposGe i Rs
  have Hj : 0 ≤ stJ (rd (i + 1)) ∧ stJ (rd (i + 1)) ≤ s + bpos i := by
    rcases countJ (rd (i + 1)) with J | J <;> omega
  have Ec : s + cpos (i + 1) = s + bpos i - stJ (rd (i + 1)) := by omega
  have Pb := countPow2Pos (show 0 ≤ s + bpos i by omega)
  have Xp : 0 < stX (rd i) := by
    obtain ⟨_, _, _, X, _⟩ := countAX (rd i) (countStartOk i (countPrev i Rs))
    exact X
  have Pr := countPow2Pos (show 0 ≤ rlen i by omega)
  have Sc : 0 ≤ s + cpos i := by omega
  have Mz' : Zs s i % pow2 (s + bpos i) = pow2 (s + cpos i) * (xz i % pow2 (rlen i)) := by
    unfold Zs xz bpos
    rw [← add_assoc, countPow2Add Sc (by omega)]
    exact Int.mul_emod_mul_of_pos _ _ (countPow2Pos Sc)
  have Xm : 0 ≤ xz i % pow2 (rlen i) := Int.emod_nonneg _ Pr.ne'
  have L : piT T (Wv s n i % pow2 (s + bpos i)) ≤ countA i - 18 := by
    rw [M, Mz']
    have P := countPiOnes T (mul_nonneg (countPow2Nonneg (s + cpos i)) Xm)
    rw [countOnesPow2Mul Sc Xm] at P
    omega
  have A1 := countPiAdd T (pow2 (s + bpos i) * (Wv s n i / pow2 (s + bpos i)))
    (Wv s n i % pow2 (s + bpos i))
  rw [Int.mul_ediv_add_emod] at A1
  have A2 := countPiQuot T (s + bpos i) (stJ (rd (i + 1))) (dlt i)
    (Wv s n i / pow2 (s + bpos i)) Hj Dl
  rw [← Ec] at A2
  have A3 := countPiAdd T (Wv s n (i + 1)) (Vt s i)
  have e : Wv s n (i + 1) + Vt s i = pow2 (s + bpos i) * (Wv s n i / pow2 (s + bpos i))
      + dlt i * pow2 (s + cpos (i + 1)) := by
    rw [E]
    ring
  rw [e] at A3
  omega

private theorem countWChain (s : ℤ) (n i : ℕ) (T : ℤ) (B : bounded n) (Hi : i ≤ n)
    (Hs : (n : ℤ) + 2 ≤ s) :
    piT T (Gv s n) ≤ piT T (Wv s n i) + cpos i + 3 * zsum countA i := by
  induction i with
  | zero =>
    have e : Gv s n = Wv s n 0 := by
      unfold Gv Wv
      rw [countZsumZero, sub_zero]
    have c0 : cpos 0 = 0 := rfl
    rw [e, c0, countZsumZero]
    omega
  | succ i ih =>
    have Ln : i < n := by omega
    have IH := ih (by omega)
    have St := countWStep s n i T B Ln Hs
    obtain ⟨X, V, X1, _⟩ := countV s n i T B Ln Hs
    have Lv := (countReadingOmega n i B Ln).2
    have Rs := (countLength n i B Ln).2.2.2
    have EC := (coordCStep i Rs).2
    unfold bpos at EC
    rw [countZsumSucc]
    have := countAGe i
    rcases countJ (rd (i + 1)) with J | J <;> rw [J] at EC <;> omega

theorem count24 (s : ℤ) (n i : ℕ) (t : ℤ) :
    bounded n → i ≤ n → (n : ℤ) + 2 ≤ s → reaches i t → Fc s n t ≤ cpos i + 10 * Bn n := by
  intro B Hi Hs R
  unfold Fc
  have C := countWChain s n i (t + s) B Hi Hs
  have Tp := countWTop s n i t B Hi Hs R
  have A0 : ∀ l, 0 ≤ countA l := fun l ↦ le_trans (by omega) (countAGe l)
  have M := countZsumMono countA A0 (show i + 1 ≤ n + 1 by omega)
  rw [countZsumSucc countA i] at M
  have Z0 : 0 ≤ zsum countA i := countZsumMono countA A0 (Nat.zero_le i)
  have h1 := countTotal n
  have h2 := countBnGe n
  have h3 := A0 i
  omega

theorem count25 (s : ℤ) (n i : ℕ) (t : ℤ) :
    bounded n → i + 1 ≤ n → (n : ℤ) + 2 ≤ s → reaches (i + 1) t →
      5 * Fc s n t ≤ 5 * cpos i + 2 * max 0 (t - cpos i) + 50 * Bn n := by
  intro B Hi Hs R
  unfold Fc
  have Ln : i < n := by omega
  have C := countWChain s n i (t + s) B (by omega) Hs
  have St := countWStep s n i (t + s) B Ln Hs
  have Tp := countWTop s n (i + 1) t B Hi Hs R
  obtain ⟨X, V, X1, X2⟩ := countV s n i (t + s) B Ln Hs
  have Lv := (countReadingOmega n i B Ln).2
  have A0 : ∀ l, 0 ≤ countA l := fun l ↦ le_trans (by omega) (countAGe l)
  have M := countZsumMono countA A0 (show i + 1 + 1 ≤ n + 1 by omega)
  rw [countZsumSucc countA (i + 1), countZsumSucc countA i] at M
  have Z0 : 0 ≤ zsum countA i := countZsumMono countA A0 (Nat.zero_le i)
  have T := countTotal n
  have h2 := countBnGe n
  have h3 := countAGe i
  have h4 := countAGe (i + 1)
  omega

private theorem countSumLe (a : ℤ) (l : List Term) (Hok : termsOk l)
    (H : ∀ t ∈ l, t.1 = true → t.2 ≤ a) : termsSum l ≤ l.length * pow2 a := by
  induction l with
  | nil => simp [countSumNil]
  | cons t l ih =>
    obtain ⟨sg, e⟩ := t
    have IH := ih (fun t ht ↦ Hok t (List.mem_cons_of_mem _ ht))
      fun t ht ↦ H t (List.mem_cons_of_mem _ ht)
    rw [countSumCons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 := countPow2Nonneg a
    cases sg
    · rw [countValFalse]
      have := countPow2Nonneg e
      omega
    · rw [countValTrue]
      have := countPow2Mono (H _ List.mem_cons_self rfl)
      dsimp only at this
      omega

private theorem countSumGe (a : ℤ) (l : List Term) (H : ∀ t ∈ l, t.2 ≤ a) :
    -((l.length : ℤ) * pow2 a) ≤ termsSum l := by
  induction l with
  | nil => simp [countSumNil]
  | cons t l ih =>
    obtain ⟨sg, e⟩ := t
    have IH := ih fun t ht ↦ H t (List.mem_cons_of_mem _ ht)
    rw [countSumCons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 := countPow2Mono (H _ List.mem_cons_self)
    have h2 := countPow2Nonneg e
    dsimp only at h1
    cases sg
    · rw [countValFalse]
      omega
    · rw [countValTrue]
      omega

private theorem countNegs (l : List Term) (Hok : termsOk l) (H : ∀ t ∈ l, t.1 = false) :
    0 ≤ -termsSum l ∧ ones (-termsSum l) ≤ l.length := by
  induction l with
  | nil => simp [countSumNil, countOnesZero]
  | cons t l ih =>
    obtain ⟨sg, e⟩ := t
    have Hs : sg = false := H _ List.mem_cons_self
    subst Hs
    have Oe : 0 ≤ e := Hok _ List.mem_cons_self
    obtain ⟨I1, I2⟩ := ih (fun t ht ↦ Hok t (List.mem_cons_of_mem _ ht))
      fun t ht ↦ H t (List.mem_cons_of_mem _ ht)
    have Pe := countPow2Pos Oe
    have E : -termsSum ((false, e) :: l) = pow2 e + -termsSum l := by
      rw [countSumCons, countValFalse]
      ring
    rw [E, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨by omega, ?_⟩
    have A := countOnesAdd Pe.le I1
    have P1 := countOnesPow2Mul Oe (show (0 : ℤ) ≤ 1 by omega)
    rw [mul_one, countOnesOne] at P1
    omega

private theorem countPiNegK (h k : ℤ) (Hh : 0 ≤ h) (Hk : 1 ≤ k) : h - k + 1 ≤ piT h (-k) := by
  have A := countPiAdd h (-k) (k - 1)
  rw [show -k + (k - 1) = -1 by ring, countPiNegOne Hh] at A
  have O := countPiOnes h (show 0 ≤ k - 1 by omega)
  have := countOnesLe (show 0 ≤ k - 1 by omega)
  omega

private theorem countNegCore (v h k L : ℤ) (mid : List Term) (H : ℤ) (Hv : 0 ≤ v)
    (Hh : 0 ≤ h) (Hk : 1 ≤ k) (F : ∀ t ∈ mid, t.1 = false ∧ v ≤ t.2)
    (HH : pow2 (v + h) ∣ H) (EL : L / pow2 v = -k) :
    h - k - (mid.length : ℤ) + 1 ≤
      piT (v + h) (L + termsSum mid + H) - piT v (L + termsSum mid + H) := by
  have Pv := countPow2Pos Hv
  rw [countPiSplit _ Hv Hh]
  obtain ⟨m, rfl⟩ := HH
  obtain ⟨Os, Es⟩ := countSumHigh v mid (fun t ht ↦ (F t ht).2) Hv
  have Fn : ∀ t ∈ shiftTerms (-v) mid, t.1 = false := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact (F u hu).1
  obtain ⟨Ng, No⟩ := countNegs _ Os Fn
  have Le : (shiftTerms (-v) mid).length = mid.length := List.length_map _
  have E : (L + termsSum mid + pow2 (v + h) * m) / pow2 v
      = -k + termsSum (shiftTerms (-v) mid) + pow2 h * m := by
    have e : L + termsSum mid + pow2 (v + h) * m
        = L + pow2 v * (termsSum (shiftTerms (-v) mid) + pow2 h * m) := by
      rw [Es, countPow2Add Hv Hh]
      ring
    rw [e, Int.add_mul_ediv_left _ _ Pv.ne', EL, add_assoc]
  rw [E]
  rw [countPiPeriodic _ (dvd_mul_right (pow2 h) m)]
  have A := countPiAdd h (-k + termsSum (shiftTerms (-v) mid))
    (-termsSum (shiftTerms (-v) mid))
  rw [add_neg_cancel_right] at A
  have O := countPiOnes h Ng
  have := countPiNegK h k Hh Hk
  omega

theorem countNegIsolated (l : List Term) (B v h : ℤ) :
    (l.length : ℤ) ≤ B → termsOk l → (false, v) ∈ l →
      (∀ e, (true, e) ∈ l → e < v - h ∨ v + h < e) →
      10 * B < h →
      h - 4 * B ≤ piT (v + h) (termsSum l) - piT v (termsSum l) := by
  intro Hl Hok Hin Hpos Hh
  have B0 : 0 ≤ B := le_trans (Int.natCast_nonneg _) Hl
  have h0 : 0 ≤ h := by omega
  have v0 : 0 ≤ v := Hok _ Hin
  have Pv := countPow2Pos v0
  have E1 := countSumFilter (fun t ↦ decide (t.2 ≤ v)) l
  have N1 := countLenFilter (fun t ↦ decide (t.2 ≤ v)) l
  generalize hlo : l.filter (fun t ↦ decide (t.2 ≤ v)) = lo at E1 N1
  generalize hrest : (l.filter fun t ↦ !decide (t.2 ≤ v)) = rest at E1 N1
  have E2 := countSumFilter (fun t ↦ decide (t.2 < v + h)) rest
  have N2 := countLenFilter (fun t ↦ decide (t.2 < v + h)) rest
  generalize hmid : rest.filter (fun t ↦ decide (t.2 < v + h)) = mid at E2 N2
  generalize hhi : (rest.filter fun t ↦ !decide (t.2 < v + h)) = hi at E2 N2
  have mlo : ∀ t, t ∈ lo ↔ t ∈ l ∧ t.2 ≤ v := by
    intro t
    rw [← hlo, List.mem_filter, decide_eq_true_eq]
  have mrest : ∀ t, t ∈ rest ↔ t ∈ l ∧ v < t.2 := by
    intro t
    rw [← hrest, List.mem_filter]
    simp
  have mmid : ∀ t, t ∈ mid ↔ t ∈ rest ∧ t.2 < v + h := by
    intro t
    rw [← hmid, List.mem_filter, decide_eq_true_eq]
  have mhi : ∀ t, t ∈ hi ↔ t ∈ rest ∧ v + h ≤ t.2 := by
    intro t
    rw [← hhi, List.mem_filter]
    simp
  have Olo : termsOk lo := fun t ht ↦ Hok t ((mlo t).mp ht).1
  have Iv : (false, v) ∈ lo := (mlo _).mpr ⟨Hin, le_rfl⟩
  have S2 : -((lo.length : ℤ) * pow2 v) ≤ termsSum lo :=
    countSumGe v lo fun t ht ↦ ((mlo t).mp ht).2
  have S1 : termsSum lo < 0 := by
    have hp := List.perm_cons_erase Iv
    have e1 : termsSum lo = -pow2 v + termsSum (lo.erase (false, v)) := countSumPerm hp
    have e2 : lo.length = (lo.erase (false, v)).length + 1 := hp.length_eq
    have U : termsSum (lo.erase (false, v))
        ≤ ((lo.erase (false, v)).length : ℤ) * pow2 (v - h) := by
      refine countSumLe _ _ (fun t ht ↦ Olo t (List.erase_sublist.subset ht)) ?_
      intro t ht hs
      obtain ⟨sg, e⟩ := t
      have hs' : sg = true := hs
      subst hs'
      have h1 := (mlo _).mp (List.erase_sublist.subset ht)
      have h2 := Hpos e h1.1
      have h3 : e ≤ v := h1.2
      change e ≤ v - h
      omega
    have W : ((lo.erase (false, v)).length : ℤ) * pow2 (v - h) < pow2 v := by
      have Lab : ((lo.erase (false, v)).length : ℤ) ≤ B := by omega
      rcases le_or_gt 0 (v - h) with D | D
      · have e : pow2 v = pow2 h * pow2 (v - h) := by
          rw [← countPow2Add h0 D]
          congr 1
          ring
        have P := countPow2Pos D
        have BP : B < pow2 h := lt_of_lt_of_le (countLtPow B0) (countPow2Mono (by omega))
        rw [e]
        exact mul_lt_mul_of_pos_right (lt_of_le_of_lt Lab BP) P
      · rw [countPow2Neg D, mul_zero]
        exact Pv
    omega
  have Hk : 1 ≤ -(termsSum lo / pow2 v) ∧ -(termsSum lo / pow2 v) ≤ (lo.length : ℤ) := by
    have h1 : termsSum lo / pow2 v < 0 := Int.ediv_neg_of_neg_of_pos S1 Pv
    have h2 : -(lo.length : ℤ) ≤ termsSum lo / pow2 v :=
      Int.le_ediv_of_mul_le Pv (by rwa [neg_mul])
    omega
  have Fm : ∀ t ∈ mid, t.1 = false ∧ v ≤ t.2 := by
    intro t ht
    obtain ⟨sg, e⟩ := t
    obtain ⟨hr, G⟩ := (mmid _).mp ht
    obtain ⟨hl, F⟩ := (mrest _).mp hr
    have G' : e < v + h := G
    have F' : v < e := F
    refine ⟨?_, F'.le⟩
    cases sg
    · rfl
    · have := Hpos e hl
      omega
  have Dh : pow2 (v + h) ∣ termsSum hi :=
    countSumDivide _ _ (by omega) fun t ht ↦ ((mhi t).mp ht).2
  have C := countNegCore v h (-(termsSum lo / pow2 v)) (termsSum lo) mid (termsSum hi)
    v0 h0 Hk.1 Fm Dh (neg_neg _).symm
  have El : termsSum l = termsSum lo + termsSum mid + termsSum hi := by omega
  rw [El]
  omega

private theorem countTestBit (x : ℤ) (n : ℕ) : x.testBit n = decide (x / 2 ^ n % 2 = 1) := by
  cases x with
  | ofNat m =>
    change m.testBit n = decide ((m : ℤ) / 2 ^ n % 2 = 1)
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    have e : ((m : ℤ) / 2 ^ n % 2) = ((m / 2 ^ n % 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [e]
    omega
  | negSucc m =>
    change (!m.testBit n) = decide (Int.negSucc m / 2 ^ n % 2 = 1)
    have P : (0 : ℤ) < 2 ^ n := by positivity
    have e : (Int.ediv (m : ℤ) (2 ^ n)) = ((m / 2 ^ n : ℕ) : ℤ) := by
      change (m : ℤ) / 2 ^ n = _
      push_cast
      rfl
    rw [Int.negSucc_ediv m P, e, Nat.testBit_eq_decide_div_mod_eq, ← decide_not,
      decide_eq_decide]
    omega

private theorem countZBitNat (x j : ℤ) (hj : 0 ≤ j) :
    zTestBit x j = decide (x / pow2 j % 2 = 1) := by
  unfold zTestBit
  rw [ite_eq_left hj, countTestBit, countPow2Eq hj]

private theorem countZBitMod (x j n : ℤ) (hj : 0 ≤ j) (hn : j < n) :
    zTestBit (x % pow2 n) j = zTestBit x j := by
  rw [countZBitNat _ _ hj, countZBitNat _ _ hj, decide_eq_decide]
  have Pj := countPow2Pos hj
  have e1 : pow2 n = pow2 j * (2 * pow2 (n - j - 1)) := by
    rw [← countPow2Succ (by omega), ← countPow2Add hj (by omega)]
    congr 1
    ring
  have e2 : x / pow2 j
      = x % pow2 n / pow2 j + 2 * (pow2 (n - j - 1) * (x / pow2 n)) := by
    have h : x = x % pow2 n + pow2 j * (2 * (pow2 (n - j - 1) * (x / pow2 n))) := by
      have h1 := Int.emod_add_mul_ediv x (pow2 n)
      linear_combination -h1 + (x / pow2 n) * e1
    conv_lhs => rw [h]
    rw [Int.add_mul_ediv_left _ _ Pj.ne']
  rw [e2, Int.add_mul_emod_self_left]

private theorem countZBitShift (m j y : ℤ) (hm : 0 ≤ m) (hj : 0 ≤ j) :
    zTestBit (pow2 m * y) j = zTestBit y (j - m) := by
  have Pm := countPow2Pos hm
  have Pj := countPow2Pos hj
  rcases le_or_gt m j with h | h
  · have d : 0 ≤ j - m := by omega
    rw [countZBitNat _ _ hj, countZBitNat _ _ d]
    have e : pow2 j = pow2 m * pow2 (j - m) := by
      rw [← countPow2Add hm d]
      congr 1
      ring
    rw [e, Int.mul_ediv_mul_of_pos _ _ Pm]
  · have e1 : zTestBit y (j - m) = false := ite_eq_right (by omega)
    have e2 : pow2 m = pow2 j * (2 * pow2 (m - j - 1)) := by
      rw [← countPow2Succ (by omega), ← countPow2Add hj (by omega)]
      congr 1
      ring
    have e3 : pow2 m * y / pow2 j = 2 * (pow2 (m - j - 1) * y) := by
      rw [e2, mul_assoc, Int.mul_ediv_cancel_left _ Pj.ne', mul_assoc]
    rw [countZBitNat _ _ hj, e1, e3, decide_eq_false_iff_not]
    omega

theorem countNegRun (l : List Term) (B a v w : ℤ) :
    (l.length : ℤ) ≤ B → termsOk l → 0 ≤ a →
      (∀ e, (true, e) ∈ l → e < a ∨ w ≤ e) →
      a + 2 * B ≤ v → v < w → zTestBit (termsSum l) v = true →
      termsSum (l.filter fun t ↦ decide (t.2 ≤ v)) < 0 ∧
        w - v - 4 * B ≤ piT w (termsSum l) - piT v (termsSum l) := by
  intro Hl Hok Ha Hpos Hv Hw Ht
  have B0 : 0 ≤ B := le_trans (Int.natCast_nonneg _) Hl
  have v0 : 0 ≤ v := by omega
  have Pv := countPow2Pos v0
  have E1 := countSumFilter (fun t ↦ decide (t.2 ≤ v)) l
  have N1 := countLenFilter (fun t ↦ decide (t.2 ≤ v)) l
  generalize hlo : l.filter (fun t ↦ decide (t.2 ≤ v)) = lo at E1 N1 ⊢
  generalize hrest : (l.filter fun t ↦ !decide (t.2 ≤ v)) = rest at E1 N1
  have E2 := countSumFilter (fun t ↦ decide (t.2 < w)) rest
  have N2 := countLenFilter (fun t ↦ decide (t.2 < w)) rest
  generalize hmid : rest.filter (fun t ↦ decide (t.2 < w)) = mid at E2 N2
  generalize hhi : (rest.filter fun t ↦ !decide (t.2 < w)) = hi at E2 N2
  have mlo : ∀ t, t ∈ lo ↔ t ∈ l ∧ t.2 ≤ v := by
    intro t
    rw [← hlo, List.mem_filter, decide_eq_true_eq]
  have mrest : ∀ t, t ∈ rest ↔ t ∈ l ∧ v < t.2 := by
    intro t
    rw [← hrest, List.mem_filter]
    simp
  have mmid : ∀ t, t ∈ mid ↔ t ∈ rest ∧ t.2 < w := by
    intro t
    rw [← hmid, List.mem_filter, decide_eq_true_eq]
  have mhi : ∀ t, t ∈ hi ↔ t ∈ rest ∧ w ≤ t.2 := by
    intro t
    rw [← hhi, List.mem_filter]
    simp
  have Olo : termsOk lo := fun t ht ↦ Hok t ((mlo t).mp ht).1
  have S1 : termsSum lo < 0 := by
    by_contra N
    have U : termsSum lo ≤ (lo.length : ℤ) * pow2 a := by
      refine countSumLe _ _ Olo ?_
      intro t ht hs
      obtain ⟨sg, e⟩ := t
      have hs' : sg = true := hs
      subst hs'
      have h1 := (mlo _).mp ht
      have h2 := Hpos e h1.1
      have h3 : e ≤ v := h1.2
      change e ≤ a
      omega
    have W : (lo.length : ℤ) * pow2 a < pow2 v := by
      have Pa := countPow2Pos Ha
      have Lb : (lo.length : ℤ) < pow2 (2 * B) := by
        have h1 := countLtPow B0
        have h2 := countPow2Mono (show B ≤ 2 * B by omega)
        omega
      have h3 : pow2 (2 * B) * pow2 a ≤ pow2 v := by
        rw [← countPow2Add (by omega) Ha]
        exact countPow2Mono (by omega)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right Lb Pa) h3
    have Dr : pow2 (v + 1) ∣ termsSum rest := by
      refine countSumDivide _ _ (by omega) fun t ht ↦ ?_
      have := ((mrest t).mp ht).2
      omega
    obtain ⟨m, Dm⟩ := Dr
    rw [countZBitNat _ _ v0, decide_eq_true_eq] at Ht
    have e : termsSum l = termsSum lo + pow2 v * (2 * m) := by
      rw [E1, Dm, countPow2Succ v0]
      ring
    rw [e, Int.add_mul_ediv_left _ _ Pv.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega)] at Ht
    omega
  refine ⟨S1, ?_⟩
  have S2 : -((lo.length : ℤ) * pow2 v) ≤ termsSum lo :=
    countSumGe v lo fun t ht ↦ ((mlo t).mp ht).2
  have Hk : 1 ≤ -(termsSum lo / pow2 v) ∧ -(termsSum lo / pow2 v) ≤ (lo.length : ℤ) := by
    have h1 : termsSum lo / pow2 v < 0 := Int.ediv_neg_of_neg_of_pos S1 Pv
    have h2 : -(lo.length : ℤ) ≤ termsSum lo / pow2 v :=
      Int.le_ediv_of_mul_le Pv (by rwa [neg_mul])
    omega
  have Fm : ∀ t ∈ mid, t.1 = false ∧ v ≤ t.2 := by
    intro t ht
    obtain ⟨sg, e⟩ := t
    obtain ⟨hr, G⟩ := (mmid _).mp ht
    obtain ⟨hl, F⟩ := (mrest _).mp hr
    have G' : e < w := G
    have F' : v < e := F
    refine ⟨?_, F'.le⟩
    cases sg
    · rfl
    · have := Hpos e hl
      omega
  have ew : v + (w - v) = w := by ring
  have Dh : pow2 (v + (w - v)) ∣ termsSum hi := by
    rw [ew]
    exact countSumDivide _ _ (by omega) fun t ht ↦ ((mhi t).mp ht).2
  have C := countNegCore v (w - v) (-(termsSum lo / pow2 v)) (termsSum lo) mid (termsSum hi)
    v0 (by omega) Hk.1 Fm Dh (neg_neg _).symm
  rw [ew] at C
  have El : termsSum l = termsSum lo + termsSum mid + termsSum hi := by omega
  rw [El]
  omega

private theorem countWeightSplit (base c T Y : ℤ) (l : List Segment) (Hb : 0 ≤ base)
    (HT : 0 ≤ T) (Hc : 0 ≤ c ∧ c ≤ 3) (H : ∀ s ∈ l, 2 ≤ s.1)
    (Hp : ∀ pre sg post, l = pre ++ sg :: post →
      T ≤ base + 3 * segLen (sg :: post) / 2 ∨
        3 * segLen (sg :: post) / 2 + segLen (sg :: post) + 2 ≤ Y) :
    ∃ V1 V2, segWeight base c l = V1 + V2 ∧ pow2 T ∣ V1 ∧
      0 ≤ V2 ∧ V2 ≤ (l.length : ℤ) * pow2 (base + Y) := by
  induction l generalizing c with
  | nil =>
    exact ⟨0, 0, rfl, dvd_zero _, le_rfl, by simp⟩
  | cons s l ih =>
    have Hl : ∀ x ∈ l, 2 ≤ x.1 := fun x hx ↦ H x (List.mem_cons_of_mem _ hx)
    have Hd := H s List.mem_cons_self
    obtain ⟨V1, V2, E, D, B1, B2⟩ := ih 1 (by omega) Hl fun pre sg post Es ↦
      Hp (s :: pre) sg post (by rw [Es, List.cons_append])
    have Hp0 := Hp [] s l rfl
    obtain ⟨K1, K2⟩ := countSegK s Hd
    have Ln := countSegLenNonneg l Hl
    have P0 : 0 ≤ base + 3 * segLen (s :: l) / 2 := by
      rw [countSegLenCons]
      omega
    have E8 : 8 ≤ pow2 (segK s + 2) := by
      rw [show (8 : ℤ) = pow2 3 from rfl]
      exact countPow2Mono (by omega)
    have PP := countPow2Pos P0
    have PY := countPow2Nonneg (base + Y)
    have ew : segWeight base c (s :: l)
        = (pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2)
          + segWeight base 1 l := rfl
    have eL : ((s :: l).length : ℤ) * pow2 (base + Y)
        = (l.length : ℤ) * pow2 (base + Y) + pow2 (base + Y) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [ew, eL]
    rcases Hp0 with Hi | Lo
    · refine ⟨(pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2) + V1, V2,
        by rw [E]; ring, ?_, B1, by omega⟩
      exact dvd_add ((countPow2Dvd HT Hi).mul_left _) D
    · refine ⟨V1, (pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2) + V2,
        by rw [E]; ring, D, ?_⟩
      have U : (pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2)
          ≤ pow2 (base + Y) := by
        refine le_trans (mul_le_mul_of_nonneg_right
          (show pow2 (segK s + 2) - c ≤ pow2 (segK s + 2) by omega) PP.le) ?_
        rw [← countPow2Add (by omega) P0]
        refine countPow2Mono ?_
        rw [countSegLenCons] at Lo ⊢
        omega
      have U0 : 0 ≤ (pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: l) / 2) :=
        mul_nonneg (by omega) PP.le
      omega

private theorem countNBound (m M d V2 A C B : ℤ) (HM : 0 < M) (HA : 1 ≤ A)
    (HC : 2 * B + 1 ≤ C) (Hm : 1 ≤ m ∧ m ≤ B) (Hd : -M ≤ d ∧ d < M)
    (HV : 0 ≤ V2 ∧ V2 ≤ B * (M * A)) :
    -(M * A * C) ≤ -m * M + d - V2 ∧ -m * M + d - V2 < 0 := by
  have B0 : 0 ≤ B := by omega
  have U1 : M ≤ M * A := le_mul_of_one_le_right HM.le HA
  have U2 : M ≤ m * M := le_mul_of_one_le_left HM.le Hm.1
  have U2' : m * M ≤ B * M := mul_le_mul_of_nonneg_right Hm.2 HM.le
  have U3 : B * M ≤ B * (M * A) := mul_le_mul_of_nonneg_left U1 B0
  have U4 : M * A * (2 * B + 1) ≤ M * A * C := mul_le_mul_of_nonneg_left HC (by omega)
  have e : M * A * (2 * B + 1) = B * (M * A) + B * (M * A) + M * A := by ring
  rw [neg_mul]
  omega

theorem count53 (s : ℤ) (n i : ℕ) (l0 : List Term) (h : ℤ) :
    bounded n → i + 1 ≤ n → (n : ℤ) + 2 ≤ s → x0Rep l0 →
      2 * h < bpos i - cpos i → 100 * Bn n < h →
      (∀ e, (true, e) ∈ WTerms s n i l0 → e < s + bpos i - h ∨ s + bpos i + h < e) →
      ∃ b, posB (i + 1) = some b ∧ 2 * b < 2 * bpos i + h := by
  intro Bd Hi Hs X0 Hh HB Hpos
  have Ln : i < n := by omega
  have RS : reading (i + 1) ≠ none := countReading Bd Hi
  have BG8 := countBnGe n
  obtain ⟨t, ht⟩ : ∃ t, t = bpos i + (h + 1) / 2 := ⟨_, rfl⟩
  suffices Core : reaches (i + 1) t → False by
    rw [countPosB _ RS]
    cases Er' : stR (rd (i + 1)) with
    | some r' =>
      rw [Option.map_some]
      rcases lt_or_ge (2 * (cpos (i + 1) + r')) (2 * bpos i + h) with L | L
      · exact ⟨_, rfl, L⟩
      · refine (Core fun b Hb ↦ ?_).elim
        rw [countPosB _ RS, Er', Option.map_some, Option.some.injEq] at Hb
        omega
    | none =>
      refine (Core fun b Hb ↦ ?_).elim
      rw [countPosB _ RS, Er'] at Hb
      cases Hb
  intro Reach
  obtain ⟨Ok, ES⟩ := countWSum s n i l0 Bd (by omega) Hs X0
  have Ln0 := countWLength s n i l0 Bd (by omega) Hs X0
  generalize hl : WTerms s n i l0 = l at Ok ES Ln0 Hpos
  have TopS := countWTop s n (i + 1) t Bd Hi Hs Reach
  have Total := countTotal n
  have AsumS : ∀ j, j ≤ n → countA j ≤ zsum countA (n + 1) := by
    intro j hj
    have A0 : ∀ q, 0 ≤ countA q := fun q ↦ le_trans (by omega) (countAGe q)
    have h1 := countZsumMono countA A0 (show j + 1 ≤ n + 1 by omega)
    rw [countZsumSucc countA j] at h1
    have h2 : 0 ≤ zsum countA j := countZsumMono countA A0 (Nat.zero_le j)
    omega
  have ABi := AsumS i (by omega)
  have ABs := AsumS (i + 1) Hi
  generalize hB : Bn n = B at HB BG8 Ln0 Total
  obtain ⟨Er, R1, _, Rs⟩ := countLength n i Bd Ln
  have N := (countStep i Rs).1
  have CG := countCposGe i (countPrev i Rs)
  have CG' := countCposGe (i + 1) RS
  have Eb : bpos i = cpos i + rlen i := rfl
  have Sa : 0 ≤ s + cpos i := by omega
  have Lo : 0 < s + bpos i - h := by omega
  have So := countStartOk i (countPrev i Rs)
  have Top : zTestBit (stX (rd i)) (rlen i - 1) = true := by
    obtain ⟨_, _, _, _, _, _, _, _, _, Top, _⟩ := countReadX _ _ So Er
    unfold zTestBit
    rw [ite_eq_left (by omega)]
    exact Top
  obtain ⟨M, EW⟩ := count23 s n i Bd Ln Hs
  have Pb := countPow2Pos (show 0 ≤ s + bpos i by omega)
  have Bit : ∀ j, 0 ≤ j → j < s + bpos i →
      zTestBit (Wv s n i) j = zTestBit (stX (rd i)) (j - (s + cpos i)) := by
    intro j j0 j1
    rw [← countZBitMod (Wv s n i) j (s + bpos i) j0 j1, M, countZBitMod _ _ _ j0 j1]
    unfold Zs
    exact countZBitShift _ _ _ Sa j0
  have Tv : zTestBit (Wv s n i) (s + bpos i - 1) = true := by
    rw [Bit _ (by omega) (by omega),
      show s + bpos i - 1 - (s + cpos i) = rlen i - 1 by omega]
    exact Top
  have Neg := (countNegRun l B (s + bpos i - h) (s + bpos i - 1) (s + bpos i + h)
    (by omega) Ok (by omega) (fun e He ↦ by have := Hpos e He; omega) (by omega) (by omega)
    (by rw [ES]; exact Tv)).1
  have Ri : reaches i (bpos i) := by
    intro b' Hb'
    rw [countPosB _ (countPrev i Rs), Er, Option.map_some, Option.some.injEq] at Hb'
    omega
  have Top_i := countWTop s n i (bpos i) Bd (by omega) Hs Ri
  rw [add_comm (bpos i) s] at Top_i
  have NoBit : ∀ j, s + bpos i - h + 2 * B ≤ j → j ≤ s + bpos i - 5 * B →
      zTestBit (Wv s n i) j = true → False := by
    intro j j0 j1 Tj
    have Run := (countNegRun l B (s + bpos i - h) j (s + bpos i) (by omega) Ok (by omega)
      (fun e He ↦ by have := Hpos e He; omega) (by omega) (by omega) (by rw [ES]; exact Tj)).2
    rw [ES] at Run
    have := countPiNonneg j (Wv s n i)
    omega
  have Lv := (countReadingOmega n i Bd Ln).2
  have LvB : ((vsegs (rd i)).length : ℤ) ≤ B := by
    have := countAGe i
    omega
  have Segs : ∀ pre sg post, vsegs (rd i) = pre ++ sg :: post →
      h - 2 * B - 1 ≤ segLen (sg :: post) ∨ segLen (sg :: post) < 5 * B := by
    intro pre sg post Es
    obtain ⟨pre0, E0, Ne⟩ : ∃ pre0, readSegs (rd i) = pre0 ++ sg :: post ∧
        ((rd i).aux = false → pre0 ≠ []) := by
      unfold vsegs at Es
      split_ifs at Es with ha
      · exact ⟨pre, Es, fun hf ↦ by rw [ha] at hf; cases hf⟩
      · cases hr : readSegs (rd i) with
        | nil =>
          rw [hr, List.tail_nil] at Es
          exact absurd (List.append_eq_nil_iff.mp Es.symm).2 (List.cons_ne_nil _ _)
        | cons hd tail =>
          rw [hr, List.tail_cons] at Es
          exact ⟨hd :: pre, by rw [Es, List.cons_append], fun _ ↦ List.cons_ne_nil _ _⟩
    have C14 := coord14 _ _ pre0 sg post (rlen i) N Er E0 Ne
    dsimp only at C14
    obtain ⟨S2, _, Sr, First, Other⟩ := C14
    cases pre0 with
    | nil =>
      have Sv := (First rfl).2
      left
      omega
    | cons p0 pre0 =>
      have O := Other (List.cons_ne_nil _ _)
      generalize segLen (sg :: post) = Sv at S2 Sr O ⊢
      have Nn : 0 ≤ rlen i - Sv - 2 := by
        by_contra G
        unfold zTestBit at O
        rw [ite_eq_right G] at O
        cases O
      have Tj : zTestBit (Wv s n i) (s + bpos i - Sv - 2) = true := by
        rw [Bit _ (by omega) (by omega),
          show s + bpos i - Sv - 2 - (s + cpos i) = rlen i - Sv - 2 by omega]
        exact O
      rcases lt_or_ge (s + bpos i - Sv - 2) (s + bpos i - h + 2 * B) with L1 | L1
      · left
        omega
      rcases le_or_gt (s + bpos i - Sv - 2) (s + bpos i - 5 * B) with L2 | L2
      · exact (NoBit _ L1 L2 Tj).elim
      · right
        omega
  have Hbase : 0 ≤ s + bpos i - 1 := by omega
  have B0 : 0 ≤ B := by omega
  obtain ⟨V1, V2, EV, DV1, BV1, BV2⟩ := countWeightSplit (s + bpos i - 1) (vc (rd i)) (s + t)
    (15 * B) (vsegs (rd i)) Hbase (by omega)
    (by rcases countVc (rd i) with h | h <;> omega) (countVsegsOk _) (by
      intro pre sg post Es
      have := Segs pre sg post Es
      omega)
  have E1 := countSumFilter (fun x ↦ decide (x.2 ≤ s + bpos i - 1)) l
  have N1 := countLenFilter (fun x ↦ decide (x.2 ≤ s + bpos i - 1)) l
  generalize hlo : l.filter (fun x ↦ decide (x.2 ≤ s + bpos i - 1)) = lo at E1 N1 Neg
  generalize hrest : (l.filter fun x ↦ !decide (x.2 ≤ s + bpos i - 1)) = rest at E1 N1
  have E2 := countSumFilter (fun x ↦ decide (x.2 < s + t)) rest
  have N2 := countLenFilter (fun x ↦ decide (x.2 < s + t)) rest
  generalize hmid : rest.filter (fun x ↦ decide (x.2 < s + t)) = mid at E2 N2
  generalize htop : (rest.filter fun x ↦ !decide (x.2 < s + t)) = top at E2 N2
  have mlo : ∀ x, x ∈ lo ↔ x ∈ l ∧ x.2 ≤ s + bpos i - 1 := by
    intro x
    rw [← hlo, List.mem_filter, decide_eq_true_eq]
  have mrest : ∀ x, x ∈ rest ↔ x ∈ l ∧ s + bpos i - 1 < x.2 := by
    intro x
    rw [← hrest, List.mem_filter]
    simp
  have mmid : ∀ x, x ∈ mid ↔ x ∈ rest ∧ x.2 < s + t := by
    intro x
    rw [← hmid, List.mem_filter, decide_eq_true_eq]
  have mtop : ∀ x, x ∈ top ↔ x ∈ rest ∧ s + t ≤ x.2 := by
    intro x
    rw [← htop, List.mem_filter]
    simp
  have LoG : -((lo.length : ℤ) * pow2 (s + bpos i - 1)) ≤ termsSum lo :=
    countSumGe _ lo fun x hx ↦ ((mlo x).mp hx).2
  have Dr : pow2 (s + bpos i) ∣ termsSum rest := by
    refine countSumDivide _ _ (by omega) fun x hx ↦ ?_
    have := ((mrest x).mp hx).2
    omega
  obtain ⟨R, Dr⟩ := Dr
  obtain ⟨m, hm⟩ : ∃ m, m = -(termsSum lo / pow2 (s + bpos i)) := ⟨_, rfl⟩
  have Hm : 1 ≤ m ∧ m ≤ B := by
    have h1 : termsSum lo / pow2 (s + bpos i) < 0 := Int.ediv_neg_of_neg_of_pos Neg Pb
    have h2 : -(lo.length : ℤ) ≤ termsSum lo / pow2 (s + bpos i) := by
      refine Int.le_ediv_of_mul_le Pb (le_trans ?_ LoG)
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (countPow2Mono (by omega))
        (Int.natCast_nonneg _))
    omega
  have EQ : Wv s n i / pow2 (s + bpos i) = -m + R := by
    rw [← ES, E1, Dr, Int.add_mul_ediv_left _ _ Pb.ne', hm, neg_neg]
  have EC := (coordCStep i Rs).2
  have Dl : -pow2 (stJ (rd (i + 1))) ≤ dlt i ∧ dlt i < pow2 (stJ (rd (i + 1))) := coord12 _ _ N
  have Hj : 0 ≤ stJ (rd (i + 1)) ∧ stJ (rd (i + 1)) ≤ 2 := by
    rcases countJ (rd (i + 1)) with J | J <;> omega
  obtain ⟨d, hd⟩ : ∃ d, d = dlt i * pow2 (s + cpos (i + 1)) := ⟨_, rfl⟩
  have Hd : -pow2 (s + bpos i) ≤ d ∧ d < pow2 (s + bpos i) := by
    have Sc : 0 ≤ s + cpos (i + 1) := by omega
    have E : pow2 (s + bpos i) = pow2 (stJ (rd (i + 1))) * pow2 (s + cpos (i + 1)) := by
      rw [← countPow2Add Hj.1 Sc]
      congr 1
      omega
    have P := countPow2Pos Sc
    rw [hd, E, ← neg_mul]
    exact ⟨mul_le_mul_of_nonneg_right Dl.1 P.le, mul_lt_mul_of_pos_right Dl.2 P⟩
  obtain ⟨Nn, hNn⟩ : ∃ Nn, Nn = -m * pow2 (s + bpos i) + d - V2 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 = s + bpos i + 18 * B := ⟨_, rfl⟩
  have v10 : 0 ≤ v1 := by omega
  have P1 := countPow2Pos v10
  have HN : -pow2 v1 ≤ Nn ∧ Nn < 0 := by
    have U : V2 ≤ B * pow2 (s + bpos i - 1 + 15 * B) :=
      le_trans BV2 (mul_le_mul_of_nonneg_right LvB (countPow2Nonneg _))
    have U15 : pow2 (s + bpos i - 1 + 15 * B) ≤ pow2 (s + bpos i) * pow2 (15 * B) := by
      rw [← countPow2Add (by omega) (by omega)]
      exact countPow2Mono (by omega)
    have E18 : pow2 v1 = pow2 (s + bpos i) * pow2 (15 * B) * pow2 (3 * B) := by
      rw [← countPow2Add (by omega) (by omega), ← countPow2Add (by omega) (by omega), hv1]
      congr 1
      ring
    have L3 : 2 * B + 1 ≤ pow2 (3 * B) :=
      le_trans (countLtPow (by omega)).le (countPow2Mono (by omega))
    have L15 : 1 ≤ pow2 (15 * B) := countPow2Pos (by omega)
    rw [hNn, E18]
    exact countNBound m _ d V2 _ _ B Pb L15 L3 Hm Hd
      ⟨BV1, le_trans U (mul_le_mul_of_nonneg_left U15 B0)⟩
  have ENext : Wv s n (i + 1) = Nn + termsSum mid + (termsSum top - V1) := by
    have eV : Vt s i = V1 + V2 := EV
    rw [EW, EQ, eV, ← hd, hNn]
    linear_combination E2 - Dr
  have Fm : ∀ x ∈ mid, x.1 = false ∧ s + bpos i ≤ x.2 := by
    intro x hx
    obtain ⟨sg, e⟩ := x
    obtain ⟨hr, G⟩ := (mmid _).mp hx
    obtain ⟨hx', F⟩ := (mrest _).mp hr
    have G' : e < s + t := G
    have F' : s + bpos i - 1 < e := F
    refine ⟨?_, show s + bpos i ≤ e by omega⟩
    cases sg
    · rfl
    · have := Hpos e hx'
      omega
  have Dtop : pow2 (s + t) ∣ termsSum top - V1 := by
    refine dvd_sub ?_ DV1
    exact countSumDivide _ _ (by omega) fun x hx ↦ ((mtop x).mp hx).2
  have Om : termsOk mid := fun x hx ↦ Ok x ((mrest x).mp ((mmid x).mp hx).1).1
  obtain ⟨Ng, No⟩ := countNegs mid Om fun x hx ↦ (Fm x hx).1
  rw [add_comm t s, ENext, countPiPeriodic _ Dtop] at TopS
  have Hh' : 0 ≤ s + t - v1 := by omega
  have PN : s + t - v1 ≤ piT (s + t) Nn := by
    have h1 := countPiSplit Nn v10 Hh'
    rw [show v1 + (s + t - v1) = s + t by ring] at h1
    have e : Nn / pow2 v1 = -1 := by
      have e1 : Nn = (Nn + pow2 v1) + pow2 v1 * (-1) := by ring
      conv_lhs => rw [e1]
      rw [Int.add_mul_ediv_left _ _ P1.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
        zero_add]
    rw [h1, e, countPiNegOne Hh']
    have := countPiNonneg v1 Nn
    omega
  have A := countPiAdd (s + t) (Nn + termsSum mid) (-termsSum mid)
  rw [add_neg_cancel_right] at A
  have O := countPiOnes (s + t) Ng
  omega

end BusyBeaver.BB6.W28
