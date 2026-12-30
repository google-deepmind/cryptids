module

public import BusyBeaver.BB6.W28.Coord
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace BusyBeaver.BB6.W28

def lengthOk (i : ℕ) : Prop :=
  ∃ z r, reading i = some z ∧ stR z = some r ∧ r * 10 ^ 12 ≤ z.M

def bounded (n : ℕ) : Prop := ∀ i, i < n → lengthOk i

def Mz (i : ℕ) : ℤ := (rd i).M

def Kz (i : ℕ) : ℤ := stK (rd i)

def Lz (i : ℕ) : ℤ := stL (rd i)

def xz (i : ℕ) : ℤ := stX (rd i)

def ux (i : ℕ) : ℤ := xz i / pow2 (rlen i)

def isMain (i : ℕ) : Prop := (rd i).aux = false

def roundInfo : ℕ → ℕ × Mark
  | 0 => (0, (rd 0).h)
  | j + 1 =>
    let p := roundInfo j
    if (rd (j + 1)).aux then p
    else
      let z : ℕ :=
        match p.2 with
        | .S => p.1 + 1
        | _ => 0
      (z, (rd (j + 1)).h)

def zc (i : ℕ) : ℕ := (roundInfo i).1

def nextMain (i i' : ℕ) : Prop :=
  isMain i ∧ isMain i' ∧ reading i' ≠ none ∧
    (i' = i + 1 ∨ (i' = i + 2 ∧ (rd (i + 1)).aux = true))

def lamNum : ℕ → ℤ
  | 0 => 3
  | y + 1 => 3 * (5 ^ (y + 1) - lamNum y)

def lamDen (z : ℕ) : ℤ := 5 ^ (z + 1)

private theorem lp_eq {n : ℤ} (h : 0 ≤ n) : pow2 n = 2 ^ n.toNat := ite_eq_left h

private theorem lp_nonneg (n : ℤ) : 0 ≤ pow2 n := by
  unfold pow2
  split <;> positivity

private theorem lp_pos {n : ℤ} (h : 0 ≤ n) : 0 < pow2 n := by
  rw [lp_eq h]
  positivity

private theorem lp_add {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : pow2 (a + b) = pow2 a * pow2 b := by
  rw [lp_eq ha, lp_eq hb, lp_eq (by omega), Int.toNat_add ha hb, pow_add]

private theorem lp_le {a b : ℤ} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  by_cases ha : 0 ≤ a
  · rw [lp_eq ha, lp_eq (show 0 ≤ b by omega)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [show pow2 a = 0 from ite_eq_right ha]
    exact lp_nonneg b

private theorem lp_lt {a b : ℤ} (hb : 0 ≤ b) (h : a < b) : pow2 a < pow2 b := by
  by_cases ha : 0 ≤ a
  · rw [lp_eq ha, lp_eq hb]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  · rw [show pow2 a = 0 from ite_eq_right ha]
    exact lp_pos hb

private theorem lp_at {a b : ℤ} (k : ℤ) (ha : 0 ≤ a) (hk : 0 ≤ k) (h : b = a + k) :
    pow2 b = pow2 k * pow2 a := by
  rw [h, lp_add ha hk, mul_comm]

private theorem lp_succ {a b : ℤ} (ha : 0 ≤ a) (h : b = a + 1) : pow2 b = 2 * pow2 a :=
  lp_at 1 ha (by omega) h

private theorem lp_two {a b : ℤ} (ha : 0 ≤ a) (h : b = a + 2) : pow2 b = 4 * pow2 a :=
  lp_at 2 ha (by omega) h

private theorem lp_three {a b : ℤ} (ha : 0 ≤ a) (h : b = a + 3) : pow2 b = 8 * pow2 a :=
  lp_at 3 ha (by omega) h

private theorem lp_pow {k : ℤ} (hk : 0 ≤ k) (n : ℕ) : pow2 k ^ n = pow2 (k * n) := by
  rw [lp_eq hk, lp_eq (show 0 ≤ k * n by positivity), ← pow_mul,
    Int.toNat_mul hk (by omega), Int.toNat_natCast]

private theorem lp_root {b k t : ℤ} {n : ℕ} (hb : 0 ≤ b) (hk : 0 ≤ k) (hn : n ≠ 0)
    (ht : k * n ≤ t) (h : pow2 t ≤ b ^ n) : pow2 k ≤ b := by
  by_contra hc
  have h1 : b ^ n < pow2 k ^ n := pow_lt_pow_left₀ (by omega) hb hn
  rw [lp_pow hk] at h1
  have := lp_le ht
  omega

private theorem lp_power {b k t : ℤ} {n : ℕ} (hk : 0 ≤ k) (h : pow2 k ≤ b) (ht : t ≤ k * n) :
    pow2 t ≤ b ^ n := by
  refine le_trans (lp_le ht) ?_
  rw [← lp_pow hk]
  exact pow_le_pow_left₀ (lp_nonneg k) h n

private theorem lp_log_le {Y : ℤ} (h : 0 < Y) : pow2 (Nat.log2 Y.toNat) ≤ Y := by
  have h1 := Nat.log2_self_le (n := Y.toNat) (by omega)
  have a : ((2 ^ Y.toNat.log2 : ℕ) : ℤ) = pow2 (Nat.log2 Y.toNat) := by
    rw [lp_eq (by positivity), Int.toNat_natCast]
    push_cast
    rfl
  omega

private theorem lp_log_eq {Y k : ℤ} (hk : 0 ≤ k) (h1 : pow2 k ≤ Y) (h2 : Y < pow2 (k + 1)) :
    (Nat.log2 Y.toNat : ℤ) = k := by
  have h0 := lp_pos hk
  have a : ((2 ^ k.toNat : ℕ) : ℤ) = pow2 k := by
    rw [lp_eq hk]
    push_cast
    rfl
  have b : ((2 ^ (k.toNat + 1) : ℕ) : ℤ) = pow2 (k + 1) := by
    rw [lp_eq (show 0 ≤ k + 1 by omega), Int.toNat_add hk (by omega)]
    push_cast
    rfl
  have : Nat.log2 Y.toNat = k.toNat := by
    rw [Nat.log2_eq_iff (by omega)]
    omega
  omega

private theorem l_absLe {x c y : ℤ} (hc : 0 ≤ c) (h1 : -y ≤ x * c) (h2 : x * c ≤ y) :
    |x| * c ≤ y := by
  rw [← abs_of_nonneg hc, ← abs_mul]
  exact abs_le.mpr ⟨h1, h2⟩

private theorem l_absLt {x c y : ℤ} (hc : 0 ≤ c) (h1 : -y < x * c) (h2 : x * c < y) :
    |x| * c < y := by
  rw [← abs_of_nonneg hc, ← abs_mul]
  exact abs_lt.mpr ⟨h1, h2⟩

private theorem l_ofAbsLe {x c y : ℤ} (hc : 0 ≤ c) (h : |x| * c ≤ y) :
    -y ≤ x * c ∧ x * c ≤ y := by
  rw [← abs_of_nonneg hc, ← abs_mul] at h
  exact abs_le.mp h

private theorem l_ofAbsLt {x c y : ℤ} (hc : 0 ≤ c) (h : |x| * c < y) :
    -y < x * c ∧ x * c < y := by
  rw [← abs_of_nonneg hc, ← abs_mul] at h
  exact abs_lt.mp h

private theorem lam_den_succ (y : ℕ) : lamDen (y + 1) = 5 * lamDen y := by
  unfold lamDen
  rw [pow_succ, mul_comm]

private theorem lam_num_succ (y : ℕ) : lamNum (y + 1) = 3 * (lamDen y - lamNum y) := rfl

private theorem lam_range (z : ℕ) : 0 < lamDen z ∧ 0 ≤ lamNum z ∧ lamNum z ≤ lamDen z := by
  induction z with
  | zero => decide
  | succ y ih =>
    rw [lam_den_succ, lam_num_succ]
    omega

private theorem lam_tight (y : ℕ) :
    3264 * lamDen (y + 2) ≤ 10000 * lamNum (y + 2) ∧
      10000 * lamNum (y + 2) ≤ 4560 * lamDen (y + 2) := by
  induction y with
  | zero => decide
  | succ y ih =>
    rw [lam_den_succ (y + 2), lam_num_succ (y + 2)]
    omega

theorem len16 (z : ℕ) :
    2 ≤ z → 326 * lamDen z ≤ 1000 * lamNum z ∧ 1000 * lamNum z ≤ 457 * lamDen z := by
  intro hz
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 2 := ⟨z - 2, by omega⟩
  have := lam_tight y
  have := lam_range (y + 2)
  omega

private def lRatio (z : ℕ) (M K : ℤ) : Prop :=
  |K * lamDen z - lamNum z * M| * 10 ^ 9 < M * lamDen z

private theorem l_ratio_bounds (z : ℕ) (M K lo hi : ℤ) (hM : 0 < M) (hr : lRatio z M K)
    (hlo : lo * lamDen z ≤ 10000000 * lamNum z) (hhi : 10000000 * lamNum z ≤ hi * lamDen z) :
    (lo - 1) * M < 10000000 * K ∧ 10000000 * K < (hi + 1) * M := by
  have hd := (lam_range z).1
  have h := l_ofAbsLt (by norm_num) hr
  have h1 := mul_le_mul_of_nonneg_right hlo hM.le
  have h2 := mul_le_mul_of_nonneg_right hhi hM.le
  have h3 : 0 < M * lamDen z := mul_pos hM hd
  constructor
  · apply lt_of_mul_lt_mul_right _ hd.le
    linarith [h.1]
  · apply lt_of_mul_lt_mul_right _ hd.le
    linarith [h.2]

private theorem l_ratio_cases (z : ℕ) (M K : ℤ) (hM : 0 < M) (hr : lRatio z M K) :
    239 * M < 1000 * K ∧ 1000 * K < 601 * M ∧ (z = 0 → 5999999 * M < 10000000 * K) ∧
      (z = 1 → 1000 * K < 241 * M) ∧ (z ≠ 1 → 325 * M < 1000 * K) := by
  match z, hr with
  | 0, hr =>
    have h := l_ratio_bounds 0 M K 6000000 6000000 hM hr (by decide) (by decide)
    omega
  | 1, hr =>
    have h := l_ratio_bounds 1 M K 2400000 2400000 hM hr (by decide) (by decide)
    omega
  | y + 2, hr =>
    have ht := lam_tight y
    have h := l_ratio_bounds (y + 2) M K 3264000 4560000 hM hr (by omega) (by omega)
    omega

private theorem l_ratio_step_S (z : ℕ) (M K K' L' : ℤ) (hM : 10 ^ 31 < M) (hr : lRatio z M K)
    (hL : |2 * L' - (2 * (M - K) + 5 * K)| * 10 ^ 12 ≤ 60 * M)
    (hK : |4 * K' - 3 * (2 * (M - K))| * 10 ^ 12 ≤ 120 * M) :
    lRatio (z + 1) (K' + L') K' := by
  have hL1 := l_ofAbsLe (by norm_num) hL
  have hK1 := l_ofAbsLe (by norm_num) hK
  have hr1 := l_ofAbsLt (by norm_num) hr
  unfold lRatio
  rw [lam_den_succ, lam_num_succ]
  obtain ⟨hd, hn0, hn1⟩ := lam_range z
  generalize lamDen z = d at *
  generalize lamNum z = n at *
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * K' - 3 * (2 * (M - K)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * L' - (2 * (M - K) + 5 * K) := ⟨_, rfl⟩
  rw [← ha] at hK1
  rw [← hb] at hL1
  have hX : 4 * (K' * (5 * d) - 3 * (d - n) * (K' + L')) =
      -30 * (K * d - n * M) + 5 * (d * a) - 3 * ((d - n) * (a + 2 * b)) := by
    rw [ha, hb]
    ring
  have hY : 4 * ((K' + L') * (5 * d)) = 50 * (M * d) + 5 * (d * a) + 10 * (d * b) := by
    rw [ha, hb]
    ring
  have a1 := mul_le_mul_of_nonneg_left hK1.1 hd.le
  have a2 := mul_le_mul_of_nonneg_left hK1.2 hd.le
  have b1 := mul_le_mul_of_nonneg_left hL1.1 hd.le
  have b2 := mul_le_mul_of_nonneg_left hL1.2 hd.le
  have hs1 : -(240 * M) ≤ (a + 2 * b) * 10 ^ 12 := by omega
  have hs2 : (a + 2 * b) * 10 ^ 12 ≤ 240 * M := by omega
  have c1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ d - n by omega)
  have c2 := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ d - n by omega)
  have c3 := mul_le_mul_of_nonneg_right (show d - n ≤ d by omega) (show 0 ≤ 240 * M by omega)
  have hMd : 0 < M * d := mul_pos (by omega) hd
  apply l_absLt (by norm_num)
  · linarith [hr1.1, hr1.2]
  · linarith [hr1.1, hr1.2]

private theorem l_ratio_step_blank (M K K' L' : ℤ) (hM : 10 ^ 31 < M) (hK0 : 0 ≤ K)
    (hL : |2 * L' - (2 * (M - K) + 5 * K)| * 10 ^ 12 ≤ 60 * M)
    (hK : |4 * K' - 3 * (2 * (M - K) + 5 * K)| * 10 ^ 12 ≤ 120 * M) :
    lRatio 0 (K' + L') K' := by
  have hL1 := l_ofAbsLe (by norm_num) hL
  have hK1 := l_ofAbsLe (by norm_num) hK
  unfold lRatio
  rw [show lamDen 0 = 5 by decide, show lamNum 0 = 3 by decide]
  apply l_absLt (by norm_num) <;> omega

private def lSegs (l : List Segment) : Prop := ∀ s ∈ l, 2 ≤ s.1 ∧ s.1 % 2 = 0

private theorem l_len_nil : segLen [] = 0 := rfl

private theorem l_len_cons (s : Segment) (t : List Segment) :
    segLen (s :: t) = s.1 + segLen t := by
  simp [segLen]

private theorem l_tail {s : Segment} {t : List Segment} (h : lSegs (s :: t)) : lSegs t :=
  fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

private theorem l_segs_len {l : List Segment} (h : lSegs l) :
    0 ≤ segLen l ∧ segLen l % 2 = 0 := by
  induction l with
  | nil => decide
  | cons s t ih =>
    have := h s List.mem_cons_self
    have := ih (l_tail h)
    rw [l_len_cons]
    omega

private theorem l_nu_odd {m : ℕ} (h : m % 2 = 1) : padicValNat 2 m = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

private theorem l_nu_pow (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    padicValNat 2 (2 ^ k * m) = k + padicValNat 2 m := by
  rw [padicValNat.mul (by positivity) hm, padicValNat.prime_pow]

private def lParsed (n : ℕ) (z : ℤ) (l : List Segment) (u : ℤ) : Prop :=
  lSegs l ∧ 0 ≤ u ∧
    (∃ w, 0 ≤ w ∧ w < pow2 (segLen l - z) ∧ (n : ℤ) = w + u * pow2 (segLen l - z)) ∧
    (l.getLastD (0, .one)).2 ≠ .one ∧
    ∃ d c t, l = (d, c) :: t ∧ z + 2 ≤ d ∧ segK (d, c) = z + (padicValNat 2 n : ℤ) + 1 ∧
      segK (d, c) ≤ d

private theorem l_parsed_one {n : ℕ} {z w u : ℤ} {c : QDigit} (hc : c ≠ .one) (hz : 0 ≤ z)
    (he : z % 2 = 0) (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < 4) (hn : (n : ℤ) = w + u * 4)
    (hk : segK (z + 2, c) = z + (padicValNat 2 n : ℤ) + 1) (hkd : segK (z + 2, c) ≤ z + 2) :
    lParsed n z [(z + 2, c)] u := by
  have hq : segLen [(z + 2, c)] - z = 2 := by
    rw [l_len_cons, l_len_nil]
    omega
  refine ⟨?_, hu, ⟨w, hw0, ?_, ?_⟩, ?_, z + 2, c, [], rfl, le_rfl, hk, hkd⟩
  · intro s hs
    rw [List.mem_singleton] at hs
    subst hs
    exact ⟨by simp; omega, by simp; omega⟩
  · rw [hq]
    exact hw
  · rw [hq]
    exact hn
  · simpa using hc

private theorem l_parsePos (n : ℕ) : ∀ (z : ℤ) (l : List Segment) (u : ℤ), 0 ≤ z → z % 2 = 0 →
    parsePos n z = some (l, u) → lParsed n z l u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z l u hz he hp
    rw [parsePos] at hp
    by_cases hn : n = 0
    · rw [ite_eq_left hn] at hp
      cases hp
    rw [ite_eq_right hn] at hp
    rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
    · rw [ite_eq_left h] at hp
      obtain ⟨hs, hu, ⟨w, hw0, hw, heq⟩, hlast, d, c, t, hl, hd, hk, hkd⟩ :=
        ih (n / 4) (by omega) (z + 2) l u (by omega) (by omega) hp
      have ht := l_segs_len (l_tail (hl ▸ hs))
      have hlen : z + 4 ≤ segLen l := by
        rw [hl, l_len_cons]
        change z + 4 ≤ d + segLen t
        omega
      have hpow : pow2 (segLen l - z) = 4 * pow2 (segLen l - (z + 2)) :=
        lp_two (by omega) (by omega)
      have hnu : padicValNat 2 n = 2 + padicValNat 2 (n / 4) := by
        rw [← l_nu_pow 2 (show n / 4 ≠ 0 by omega)]
        congr 1
        omega
      refine ⟨hs, hu, ⟨4 * w, by omega, by omega, ?_⟩, hlast, d, c, t, hl, by omega,
        by omega, hkd⟩
      rw [hpow, show u * (4 * pow2 (segLen l - (z + 2))) =
        4 * (u * pow2 (segLen l - (z + 2))) by ring]
      omega
    · rw [ite_eq_right (by omega), ite_eq_left h, Option.map_eq_some_iff] at hp
      obtain ⟨⟨l', u'⟩, hm, heq'⟩ := hp
      simp only [Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl⟩ := heq'
      obtain ⟨hs, hu, ⟨w, hw0, hw, heq⟩, hlast, d, c, t, hl, hd, -, -⟩ :=
        ih (n / 4) (by omega) 0 l' u' le_rfl rfl hm
      have hlen := l_segs_len hs
      have hq : segLen ((z + 2, QDigit.one) :: l') - z = segLen l' + 2 := by
        rw [l_len_cons]
        change z + 2 + segLen l' - z = segLen l' + 2
        omega
      have hpow : pow2 (segLen l' + 2) = 4 * pow2 (segLen l') := lp_two (by omega) rfl
      rw [show segLen l' - 0 = segLen l' by omega] at hw heq
      refine ⟨?_, hu, ⟨4 * w + 1, by omega, by rw [hq]; omega, ?_⟩, ?_, z + 2, .one, l', rfl,
        le_rfl, ?_, ?_⟩
      · intro s hs'
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact ⟨by simp; omega, by simp; omega⟩
        · exact hs s hs'
      · rw [hq, hpow, show u' * (4 * pow2 (segLen l')) = 4 * (u' * pow2 (segLen l')) by ring]
        omega
      · rw [hl] at hlast ⊢
        simpa only [List.getLastD_cons] using hlast
      · have := l_nu_odd (show n % 2 = 1 by omega)
        simp only [segK]
        omega
      · simp only [segK]
        omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hnu : padicValNat 2 n = 1 := by
        have h1 := l_nu_pow 1 (show 2 * (n / 4) + 1 ≠ 0 by omega)
        rw [l_nu_odd (show (2 * (n / 4) + 1) % 2 = 1 by omega),
          show 2 ^ 1 * (2 * (n / 4) + 1) = n by omega] at h1
        omega
      refine l_parsed_one (w := 2) (by decide) hz he (by omega) (by omega) (by omega) (by omega)
        ?_ ?_
      · simp only [segK]
        omega
      · simp only [segK]
        omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hnu := l_nu_odd (show n % 2 = 1 by omega)
      refine l_parsed_one (w := 3) (by decide) hz he (by omega) (by omega) (by omega) (by omega)
        ?_ ?_
      · simp only [segK]
        omega
      · simp only [segK]
        omega

private theorem l_parse {a u : ℤ} {l : List Segment} (h : parse a = some (l, u)) :
    0 < a ∧ lSegs l ∧ 2 ≤ segLen l ∧ segLen l % 2 = 0 ∧
      (∃ w, 0 ≤ w ∧ w < pow2 (segLen l) ∧ a = w + u * pow2 (segLen l)) ∧
      (l.getLastD (0, .one)).2 ≠ .one ∧
      ∃ d c t, l = (d, c) :: t ∧ 2 ≤ d ∧ segK (d, c) = nu2 a + 1 ∧ segK (d, c) ≤ d := by
  unfold parse at h
  have ha : 0 < a := by
    by_contra hc
    rw [show a.toNat = 0 by omega, parsePos, ite_eq_left rfl] at h
    cases h
  obtain ⟨hs, -, ⟨w, hw0, hw, heq⟩, hlast, d, c, t, hl, hd, hk, hkd⟩ :=
    l_parsePos a.toNat 0 l u le_rfl rfl h
  rw [show segLen l - 0 = segLen l by omega] at hw heq
  have hlen := l_segs_len hs
  have htl := l_segs_len (l_tail (hl ▸ hs))
  have h2 : 2 ≤ segLen l := by
    rw [hl, l_len_cons]
    change 2 ≤ d + segLen t
    omega
  refine ⟨ha, hs, h2, hlen.2, ⟨w, hw0, hw, by omega⟩, hlast, d, c, t, hl, by omega, ?_, hkd⟩
  unfold nu2
  omega

private theorem l_segK {d : ℤ} (c : QDigit) (hd : 2 ≤ d) (he : d % 2 = 0) :
    1 ≤ segK (d, c) ∧ segK (d, c) ≤ d ∧ 3 * d ≤ 2 * carryJ (segK (d, c)) + 2 ∧
      2 ≤ carryJ (segK (d, c)) := by
  cases c <;> simp only [segK, carryJ] <;> omega

private theorem l_segSum {l : List Segment} (h : lSegs l) :
    ∀ c : ℤ, 1 ≤ c → c ≤ 3 →
      0 ≤ segSum c l ∧ segSum c l ≤ pow2 (5 * segLen l / 2 + 3) ∧ segSum c l % 2 = 0 := by
  induction l with
  | nil =>
    intro c _ _
    exact ⟨le_rfl, lp_nonneg _, rfl⟩
  | cons s t ih =>
    obtain ⟨d, g⟩ := s
    intro c hc1 hc3
    have hs : 2 ≤ d ∧ d % 2 = 0 := h (d, g) List.mem_cons_self
    have ht := l_segs_len (l_tail h)
    have hrec := ih (l_tail h) 1 le_rfl (by norm_num)
    have hk := l_segK g hs.1 hs.2
    have e1 : segSum c ((d, g) :: t) =
        pow2 (3 * segLen ((d, g) :: t) / 2) * (pow2 (segK (d, g) + 2) - c) + segSum 1 t := rfl
    have e2 : segLen ((d, g) :: t) = d + segLen t := l_len_cons _ _
    rw [e1, e2]
    obtain ⟨a, rfl⟩ : ∃ a, d = 2 * a := ⟨d / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, segLen t = 2 * b := ⟨segLen t / 2, by omega⟩
    rw [hb] at hrec ⊢
    generalize segK (2 * a, g) = k at hk ⊢
    rw [show 3 * (2 * a + 2 * b) / 2 = 3 * a + 3 * b by omega,
      show 5 * (2 * a + 2 * b) / 2 + 3 = 5 * a + 5 * b + 3 by omega]
    rw [show 5 * (2 * b) / 2 + 3 = 5 * b + 3 by omega] at hrec
    have hk8 : pow2 3 ≤ pow2 (k + 2) := lp_le (by omega)
    rw [show pow2 3 = 8 by decide] at hk8
    have hX0 := lp_nonneg (3 * a + 3 * b)
    have hprod : pow2 (3 * a + 3 * b) * pow2 (k + 2) ≤ pow2 (5 * a + 5 * b + 2) := by
      rw [← lp_add (by omega) (by omega)]
      exact lp_le (by omega)
    have hterm : pow2 (3 * a + 3 * b) * (pow2 (k + 2) - c) ≤ pow2 (5 * a + 5 * b + 2) :=
      le_trans (mul_le_mul_of_nonneg_left (by omega) hX0) hprod
    have hpos : 0 ≤ pow2 (3 * a + 3 * b) * (pow2 (k + 2) - c) := mul_nonneg hX0 (by omega)
    have hrest : pow2 (5 * b + 3) ≤ pow2 (5 * a + 5 * b + 2) := lp_le (by omega)
    have htwo : pow2 (5 * a + 5 * b + 3) = 2 * pow2 (5 * a + 5 * b + 2) :=
      lp_succ (by omega) (by omega)
    have heven : (pow2 (3 * a + 3 * b) * (pow2 (k + 2) - c)) % 2 = 0 := by
      rw [lp_succ (a := 3 * a + 3 * b - 1) (b := 3 * a + 3 * b) (by omega) (by omega), mul_assoc]
      exact Int.mul_emod_right _ _
    omega

private theorem l_eta {l : List Segment} (h : (l.getLastD (0, .one)).2 ≠ .one) :
    segEta l = 1 ∨ segEta l = 4 := by
  unfold segEta
  generalize (l.getLastD (0, .one)).2 = c at h ⊢
  cases c
  · exact absurd rfl h
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem l_readE {l : List Segment} (h : lSegs l)
    (hl : (l.getLastD (0, .one)).2 ≠ .one) :
    1 ≤ readE l ∧ readE l ≤ pow2 (5 * segLen l / 2 + 4) := by
  have hs := l_segSum h 3 (by norm_num) le_rfl
  have h0 := l_segs_len h
  have heta := l_eta hl
  have h3 : pow2 3 ≤ pow2 (5 * segLen l / 2 + 3) := lp_le (by omega)
  rw [show pow2 3 = 8 by decide] at h3
  have h4 : pow2 (5 * segLen l / 2 + 4) = 2 * pow2 (5 * segLen l / 2 + 3) :=
    lp_succ (by omega) (by omega)
  unfold readE
  omega

private theorem l_fits_step (d w e j : ℤ) (he : 0 ≤ e) (hj : 2 ≤ j) (hd : 0 ≤ d) (hw : 2 ≤ w)
    (hwe : w ≤ pow2 (e + 1)) (hwd : 2 * w ≤ pow2 d) :
    0 ≤ (2 * w - 1) * pow2 j + 1 ∧ (2 * w - 1) * pow2 j + 1 ≤ pow2 (e + 2 + j) ∧
      (2 * w - 1) * pow2 j + 1 + 2 < pow2 (d + j + 1) ∧ 4 ≤ pow2 (e + 2 + j) := by
  have hj4 : pow2 2 ≤ pow2 j := lp_le hj
  have h4 : pow2 2 ≤ pow2 (e + 2 + j) := lp_le (by omega)
  rw [show pow2 2 = 4 by decide] at hj4 h4
  have e1 : pow2 (e + 2 + j) = 2 * (pow2 (e + 1) * pow2 j) := by
    rw [← lp_add (by omega) (by omega)]
    exact lp_succ (by omega) (by omega)
  have e2 : pow2 (d + j + 1) = 2 * (pow2 d * pow2 j) := by
    rw [← lp_add hd (by omega)]
    exact lp_succ (by omega) rfl
  have m1 := mul_le_mul_of_nonneg_right hwe (show 0 ≤ pow2 j by omega)
  have m2 := mul_le_mul_of_nonneg_right hwd (show 0 ≤ pow2 j by omega)
  have m3 : 0 ≤ (2 * w - 1) * pow2 j := mul_nonneg (by omega) (by omega)
  have m4 := mul_le_mul_of_nonneg_right (show 1 ≤ pow2 d by omega) (show 0 ≤ pow2 j by omega)
  refine ⟨by omega, ?_, ?_, h4⟩
  · linarith
  · linarith

private def lNext (d' v' : ℤ) (g : QDigit) (tl : List Segment) : Bool :=
  match g with
  | .one => readFits false d' (v' + 1) tl
  | .two => readFits false d' v' tl
  | .three => readFits false (d' + 1) (2 * v' + 2) tl

private theorem l_fits_cons (b : Bool) (d v ds : ℤ) (g : QDigit) (tl : List Segment) :
    readFits b d v ((ds, g) :: tl) =
      (decide (addV b (segK (ds, g)) v ≤ pow2 d) &&
        decide (carryV (segK (ds, g)) (addV b (segK (ds, g)) v) + 2 <
          pow2 (carryD (segK (ds, g)) d)) &&
        lNext (carryD (segK (ds, g)) d)
          (carryV (segK (ds, g)) (addV b (segK (ds, g)) v)) g tl) := by
  cases g <;> rfl

private theorem l_fits_tail (M q : ℤ) (hq : q + 2 ≤ M) :
    ∀ (l : List Segment) (d v t : ℤ), lSegs l → 0 ≤ v → v ≤ pow2 (d - M + t + 2) → 2 ≤ t →
      3 * t ≤ 2 * (d - M) → t + segLen l = q → readFits false d v l = true := by
  intro l
  induction l with
  | nil =>
    intro d v t _ _ hv ht hd hs
    rw [l_len_nil] at hs
    simp only [readFits, decide_eq_true_eq]
    exact le_trans hv (lp_le (by omega))
  | cons s tl ih =>
    obtain ⟨ds, g⟩ := s
    intro d v t hok hv0 hv ht hd hsum
    have hs : 2 ≤ ds ∧ ds % 2 = 0 := hok (ds, g) List.mem_cons_self
    have htl := l_segs_len (l_tail hok)
    rw [l_len_cons] at hsum
    change t + (ds + segLen tl) = q at hsum
    have hk := l_segK g hs.1 hs.2
    rw [l_fits_cons]
    generalize segK (ds, g) = k at hk ⊢
    have hw : addV false k v = v + 2 * (pow2 k - 1) := rfl
    have hd' : carryD k d = d + carryJ k + 1 := rfl
    have hv' : carryV k (addV false k v) = (2 * addV false k v - 1) * pow2 (carryJ k) + 1 := rfl
    rw [hv', hd', hw]
    generalize carryJ k = j at hk ⊢
    have hk2 : pow2 1 ≤ pow2 k := lp_le (by omega)
    rw [show pow2 1 = 2 by decide] at hk2
    have h1 : pow2 (d - M + t + 2) ≤ pow2 (d - M + t + ds) := lp_le (by omega)
    have h2 : pow2 (k + 1) ≤ pow2 (d - M + t + ds) := lp_le (by omega)
    have h3 : pow2 (k + 1) = 2 * pow2 k := lp_succ (by omega) rfl
    have h4 : pow2 (d - M + t + ds + 1) = 2 * pow2 (d - M + t + ds) := lp_succ (by omega) rfl
    have h5 : pow2 (d - M + t + ds + 2) ≤ pow2 d := lp_le (by omega)
    have h6 : pow2 (d - M + t + ds + 2) = 2 * pow2 (d - M + t + ds + 1) :=
      lp_succ (by omega) (by omega)
    have hwu : v + 2 * (pow2 k - 1) ≤ pow2 (d - M + t + ds + 1) := by omega
    have hwd : 2 * (v + 2 * (pow2 k - 1)) ≤ pow2 d := by omega
    have hw2 : 2 ≤ v + 2 * (pow2 k - 1) := by omega
    obtain ⟨s0, s1, s2, s3⟩ := l_fits_step d _ (d - M + t + ds) j (by omega) (by omega)
      (by omega) hw2 hwu hwd
    generalize (2 * (v + 2 * (pow2 k - 1)) - 1) * pow2 j + 1 = v' at s0 s1 s2 ⊢
    have hA : pow2 (d + j + 1 - M + (t + ds) + 2) = 2 * pow2 (d - M + t + ds + 2 + j) :=
      lp_succ (by omega) (by omega)
    have hB : pow2 (d + j + 1 + 1 - M + (t + ds) + 2) = 4 * pow2 (d - M + t + ds + 2 + j) :=
      lp_two (by omega) (by omega)
    have hlast : lNext (d + j + 1) v' g tl = true := by
      cases g
      · exact ih _ _ (t + ds) (l_tail hok) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact ih _ _ (t + ds) (l_tail hok) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact ih _ _ (t + ds) (l_tail hok) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hlast, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨by omega, s2⟩

private theorem l_fits_ok (M : ℤ) (l : List Segment) (hok : lSegs l) (hq : segLen l + 2 ≤ M) :
    readFits true M 0 l = true := by
  match l, hok, hq with
  | [], _, _ =>
    simp only [readFits, decide_eq_true_eq]
    exact lp_nonneg _
  | (ds, g) :: tl, hok, hq =>
    have hs : 2 ≤ ds ∧ ds % 2 = 0 := hok (ds, g) List.mem_cons_self
    have htl := l_segs_len (l_tail hok)
    rw [l_len_cons] at hq
    change ds + segLen tl + 2 ≤ M at hq
    have hk := l_segK g hs.1 hs.2
    rw [l_fits_cons]
    generalize segK (ds, g) = k at hk ⊢
    have hw : addV true k 0 = pow2 (k + 1) - 1 := rfl
    have hd' : carryD k M = M + carryJ k + 1 := rfl
    have hv' : carryV k (addV true k 0) = (2 * addV true k 0 - 1) * pow2 (carryJ k) + 1 := rfl
    rw [hv', hd', hw]
    generalize carryJ k = j at hk ⊢
    have hk2 : pow2 2 ≤ pow2 (k + 1) := lp_le (by omega)
    rw [show pow2 2 = 4 by decide] at hk2
    have h1 : pow2 (k + 1) ≤ pow2 (ds + 1) := lp_le (by omega)
    have h2 : pow2 (ds + 1 + 1) ≤ pow2 M := lp_le (by omega)
    have h3 : pow2 (ds + 1 + 1) = 2 * pow2 (ds + 1) := lp_succ (by omega) rfl
    have hwu : pow2 (k + 1) - 1 ≤ pow2 (ds + 1) := by omega
    have hwd : 2 * (pow2 (k + 1) - 1) ≤ pow2 M := by omega
    have hw2 : 2 ≤ pow2 (k + 1) - 1 := by omega
    obtain ⟨s0, s1, s2, s3⟩ := l_fits_step M _ ds j (by omega) (by omega) (by omega) hw2 hwu hwd
    generalize (2 * (pow2 (k + 1) - 1) - 1) * pow2 j + 1 = v' at s0 s1 s2 ⊢
    have hA : pow2 (M + j + 1 - M + ds + 2) = 2 * pow2 (ds + 2 + j) :=
      lp_succ (by omega) (by omega)
    have hB : pow2 (M + j + 1 + 1 - M + ds + 2) = 4 * pow2 (ds + 2 + j) :=
      lp_two (by omega) (by omega)
    have ih := l_fits_tail M (ds + segLen tl) hq tl
    have hlast : lNext (M + j + 1) v' g tl = true := by
      cases g
      · exact ih _ _ ds (l_tail hok) (by omega) (by omega) (by omega) (by omega) rfl
      · exact ih _ _ ds (l_tail hok) (by omega) (by omega) (by omega) (by omega) rfl
      · exact ih _ _ ds (l_tail hok) (by omega) (by omega) (by omega) (by omega) rfl
    rw [hlast, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    have h5 : pow2 (k + 1) - 1 ≤ pow2 M := by omega
    exact ⟨h5, s2⟩

private theorem l_read {z : ReadingStart} {l : List Segment} {u : ℤ}
    (hp : parse z.A = some (l, u)) (hM : segLen l + 2 ≤ z.M) (hqp : segLen l < z.p)
    (hA : z.A < pow2 z.p) (hlo : pow2 (segLen l) ≤ z.A) :
    read z = some ⟨rdQ z, z.A / pow2 (segLen l), rdD z, rdE z⟩ ∧
      1 ≤ z.A / pow2 (segLen l) ∧ z.A / pow2 (segLen l) < pow2 (z.p - segLen l) := by
  obtain ⟨-, hs, h2, -, ⟨w, hw0, hw, heq⟩, -, -⟩ := l_parse hp
  have hQ : 0 < pow2 (segLen l) := lp_pos (by omega)
  have hdiv : z.A / pow2 (segLen l) = u := by
    rw [heq, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hw0 hw, zero_add]
  have h1 : 1 ≤ z.A / pow2 (segLen l) := by
    rw [Int.le_ediv_iff_mul_le hQ]
    omega
  have h3 : z.A / pow2 (segLen l) < pow2 (z.p - segLen l) := by
    rw [Int.ediv_lt_iff_lt_mul hQ, ← lp_add (by omega) (by omega),
      show z.p - segLen l + segLen l = z.p by omega]
    exact hA
  refine ⟨?_, h1, h3⟩
  rw [hdiv] at h1 h3 ⊢
  unfold read
  rw [hp]
  dsimp only
  rw [ite_eq_left ⟨l_fits_ok z.M l hs hM, hqp, by omega, h3⟩]
  simp only [rdQ, rdD, rdE, readSegs, hp]

private theorem l_startOk {z : ReadingStart} (h : startOk z = true) :
    0 < z.A ∧ z.A < pow2 z.p ∧ z.M - 2 ≤ z.p ∧ z.p ≤ z.M - 1 ∧
      (z.aux = false → z.p = z.M - 1 ∧ z.h ≠ .H) ∧ (z.aux = true → z.h ≠ .blank) := by
  unfold startOk startInRange at h
  cases ha : z.aux
  · simp only [ha, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3, h4⟩ := h
    exact ⟨h0, h1, by omega, by omega, fun _ ↦ ⟨h3, h4⟩, nofun⟩
  · simp only [ha, Bool.and_eq_true, decide_eq_true_eq, ite_true] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    exact ⟨h0, h1, by omega, by omega, nofun, fun _ ↦ h3⟩

private theorem l_next_intro {z z' : ReadingStart} {o : ReadResult} (h1 : startOk z = true)
    (h2 : read z = some o) (h3 : nextRaw z o = some z') (h4 : startInRange z' = true) :
    next z = some z' := by
  unfold next
  rw [ite_eq_left h1, h2, Option.bind_some, h3, Option.filter_some, ite_eq_left h4]

private theorem l_next_ok {z z' : ReadingStart} (h : next z = some z') : startOk z' = true := by
  unfold next at h
  split at h
  case isFalse => cases h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨o, -, h⟩ := h
  rw [Option.filter_eq_some_iff] at h
  obtain ⟨hr, hy⟩ := h
  have hret : ∀ d v a, ret d v a = some z' → startOk z' = true := by
    intro d v a h
    unfold ret at h
    split at h
    case isFalse => cases h
    injection h with h
    subst h
    have hne : (retStart d v a).h ≠ .H := by
      simp only [retStart]
      split <;> decide
    have haux : (retStart d v a).aux = false := rfl
    have hp : (retStart d v a).p = (retStart d v a).M - 1 := rfl
    unfold startOk
    rw [hy, haux]
    simp [hp, hne]
  unfold nextRaw at hr
  dsimp only at hr
  split at hr
  · exact hret _ _ _ hr
  · split at hr
    case isFalse => cases hr
    exact hret _ _ _ hr
  · split at hr
    case isFalse => cases hr
    rename_i hc
    obtain ⟨-, -, hf⟩ := hc
    split at hr
    · injection hr with hr
      subst hr
      unfold startOk
      rw [hy]
      simp only [Bool.true_and, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
        Bool.and_true, decide_eq_true_eq]
      exact hf
    · split at hr
      · rename_i hf1
        injection hr with hr
        subst hr
        unfold startOk
        rw [hy]
        simp only [Bool.true_and, ite_true, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
          Bool.and_true, decide_eq_true_eq]
        omega
      · exact hret _ _ _ hr

private theorem l_ret {d v a : ℤ} (hd : 2 ≤ d) (hv0 : 0 < v) (hv : v ≤ 3 * pow2 (d - 2))
    (ha : 2 ≤ a) :
    ∃ z, ret d v a = some z ∧ z.aux = false ∧ stK z = a / 2 ∧ stL z = d + 1 + a % 2 ∧
      (pow2 (stL z - 4) ≤ stX z ∧ stX z ≤ pow2 (stL z)) ∧ startInRange z = true := by
  have hP : 0 < pow2 (d - 2) := lp_pos (by omega)
  have h0 : pow2 d = 4 * pow2 (d - 2) := lp_two (by omega) (by omega)
  have h1 : pow2 (d + 1) = 8 * pow2 (d - 2) := lp_three (by omega) (by omega)
  have hQ : 0 < pow2 (a / 2 - 1) := lp_pos (by omega)
  have hA : (retStart d v a).A = pow2 (a / 2 - 1) * (pow2 (d + 1) - 2 * v + 1) := rfl
  have hM : (retStart d v a).M = d + a / 2 + 1 + a % 2 := rfl
  have hp : (retStart d v a).p = (retStart d v a).M - 1 := rfl
  have haux : (retStart d v a).aux = false := rfl
  obtain ⟨o, ho⟩ : ∃ o, o = pow2 (d + 1) - 2 * v + 1 := ⟨_, rfl⟩
  rw [← ho] at hA
  have ho1 : 2 * pow2 (d - 2) + 1 ≤ o := by omega
  have ho2 : o ≤ 8 * pow2 (d - 2) - 1 := by omega
  have hodd : o % 2 = 1 := by omega
  have hA0 : 0 < pow2 (a / 2 - 1) * o := mul_pos hQ (by omega)
  have hJJ : pow2 (a / 2) = 2 * pow2 (a / 2 - 1) := lp_succ (by omega) (by omega)
  have hsm : pow2 (a / 2 - 1) * o < pow2 (d + a / 2) := by
    rw [show d + a / 2 = a / 2 - 1 + (d + 1) by omega, lp_add (by omega) (by omega)]
    exact mul_lt_mul_of_pos_left (by omega) hQ
  have hK : stK (retStart d v a) = a / 2 := by
    have hn : (pow2 (a / 2 - 1) * o).toNat = 2 ^ (a / 2 - 1).toNat * o.toNat := by
      have : pow2 (a / 2 - 1) * o = ((2 ^ (a / 2 - 1).toNat * o.toNat : ℕ) : ℤ) := by
        rw [lp_eq (show 0 ≤ a / 2 - 1 by omega), Nat.cast_mul, Int.toNat_of_nonneg (by omega),
          Nat.cast_pow, Nat.cast_ofNat]
      rw [this, Int.toNat_natCast]
    unfold stK nu2
    rw [hA, hn, l_nu_pow _ (show o.toNat ≠ 0 by omega),
      l_nu_odd (show o.toNat % 2 = 1 by omega)]
    omega
  have hL : stL (retStart d v a) = d + 1 + a % 2 := by
    unfold stL
    rw [hK, hM]
    omega
  have hx : stX (retStart d v a) = o := by
    unfold stX
    rw [haux, hK, hA]
    exact Int.mul_ediv_cancel_left _ (by omega)
  refine ⟨retStart d v a, ?_, haux, hK, hL, ?_, ?_⟩
  · unfold ret
    rw [ite_eq_left]
    have hJ : retJ a = a / 2 := rfl
    have hT : retT v a = (2 * v - 1) * pow2 (a / 2) + 2 - a % 2 := rfl
    have hN : retN d a = d + a / 2 + 1 := rfl
    have hbig : pow2 (d + a / 2 + 1) = pow2 (d + 1) * pow2 (a / 2) := by
      rw [← lp_add (by omega) (by omega)]
      congr 1
      omega
    have m1 := mul_le_mul_of_nonneg_right (show 2 * v - 1 ≤ 6 * pow2 (d - 2) - 1 by omega)
      (show 0 ≤ 2 * pow2 (a / 2 - 1) by omega)
    have m2 := mul_le_mul (show 1 ≤ pow2 (d - 2) by omega)
      (show 1 ≤ pow2 (a / 2 - 1) by omega) (by norm_num) (by omega)
    refine ⟨hv0, by omega, by omega, ?_, ?_, ?_⟩
    · rw [hT, hN, hbig, h1, hJJ]
      have hb : 0 ≤ a % 2 := by omega
      linarith
    · rw [hA]
      exact hA0
    · rw [hA, hN, show d + a / 2 + 1 - 1 = d + a / 2 by omega]
      exact hsm
  · rw [hL, hx]
    have h2 : pow2 (d + 1 + a % 2 - 4) ≤ pow2 (d - 2) := lp_le (by omega)
    have h3 : pow2 (d + 1) ≤ pow2 (d + 1 + a % 2) := lp_le (by omega)
    omega
  · unfold startInRange
    have h2 : pow2 (d + a / 2) ≤ pow2 ((retStart d v a).p) := lp_le (by omega)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hA]
    exact ⟨hA0, lt_of_lt_of_le hsm h2⟩

private theorem l_rd {i : ℕ} {z : ReadingStart} (h : reading i = some z) : rd i = z := by
  unfold rd
  rw [h, Option.getD_some]

private theorem l_from_succ (n : ℕ) :
    readingFromFirst (n + 1) = (readingFromFirst n).bind next := by
  rw [readingFromFirst]

private theorem l_reading_succ (i : ℕ) : reading (i + 1) = (reading i).bind next := by
  unfold reading
  rw [← Nat.add_assoc, l_from_succ]

private theorem l_reading_next {i : ℕ} {z z' : ReadingStart} (h : reading i = some z)
    (hn : next z = some z') : reading (i + 1) = some z' := by
  rw [l_reading_succ, h, Option.bind_some, hn]

private theorem l_reading_zero {w : ReadingStart} (h : reading 0 = some w) :
    ∃ y, next y = some w := by
  unfold reading at h
  rw [show origin + 0 = 79 + 1 by unfold origin; rfl, l_from_succ,
    Option.bind_eq_some_iff] at h
  obtain ⟨y, -, hy⟩ := h
  exact ⟨y, hy⟩

private def lMain (i : ℕ) : Prop :=
  reading i = some (rd i) ∧ (rd i).aux = false ∧ startOk (rd i) = true ∧ 10 ^ 31 < Mz i ∧
    (pow2 (Lz i - 4) ≤ xz i ∧ xz i ≤ pow2 (Lz i)) ∧ lRatio (zc i) (Mz i) (Kz i)

private theorem l_K {i : ℕ} (h : lMain i) :
    239 * Mz i < 1000 * Kz i ∧ 1000 * Kz i < 601 * Mz i ∧
      (zc i = 0 → 5999999 * Mz i < 10000000 * Kz i) ∧
      (zc i = 1 → 1000 * Kz i < 241 * Mz i) ∧ (zc i ≠ 1 → 325 * Mz i < 1000 * Kz i) := by
  obtain ⟨-, -, -, hM, -, hr⟩ := h
  exact l_ratio_cases _ _ _ (by omega) hr

private theorem l_main_data {i : ℕ} (hinv : lMain i) (hlen : lengthOk i) :
    read (rd i) = some ⟨rdQ (rd i), ux i, rdD (rd i), rdE (rd i)⟩ ∧
      (1 ≤ rlen i ∧ rlen i * 10 ^ 12 ≤ Mz i ∧ rdQ (rd i) = Kz i - 1 + rlen i ∧
        rdQ (rd i) % 2 = 0 ∧ 2 ≤ rdQ (rd i)) ∧
      rdD (rd i) = Mz i + 3 * rdQ (rd i) / 2 + 1 ∧
      (pow2 (Lz i - 4 - rlen i) ≤ ux i ∧ ux i ≤ pow2 (Lz i - rlen i) ∧ 1 ≤ ux i ∧
        ux i < pow2 ((rd i).p - rdQ (rd i))) ∧
      (pow2 (3 * rdQ (rd i) / 2 + Kz i + 1) ≤ rdE (rd i) ∧
        rdE (rd i) ≤ pow2 (3 * rdQ (rd i) / 2 + Kz i + 4)) ∧
      (1 ≤ rdE (rd i) ∧ rdE (rd i) ≤ pow2 (5 * rdQ (rd i) / 2 + 4)) := by
  have hK := l_K hinv
  obtain ⟨hrd, haux, hok, hM, hx, -⟩ := hinv
  obtain ⟨z0, r, hz, hr, hr12⟩ := hlen
  rw [hrd] at hz
  injection hz with hz
  subst hz
  change r * 10 ^ 12 ≤ Mz i at hr12
  have hrl : rlen i = r := by
    unfold rlen
    rw [hr, Option.getD_some]
  unfold stR stQ at hr
  rcases hp : parse (rd i).A with - | ⟨l, u⟩
  · rw [hp] at hr
    cases hr
  rw [hp, haux] at hr
  simp only [Option.map_some, Option.some.injEq, Bool.false_eq_true, ite_false] at hr
  change segLen l - Kz i + 1 = r at hr
  obtain ⟨hA0, hsegs, hq2, hqe, -, hlast, d, g, t, hl, hd, hk, hkd⟩ := l_parse hp
  have hkk : segK (d, g) = Kz i := by
    unfold Kz stK
    omega
  have hsl : segLen l = d + segLen t := by rw [hl, l_len_cons]
  have ht : lSegs t := l_tail (hl ▸ hsegs)
  have htl := l_segs_len ht
  have hrq : rdQ (rd i) = segLen l := by simp only [rdQ, readSegs, hp]
  have hre : rdE (rd i) = readE l := by simp only [rdE, readSegs, hp]
  have hrD : rdD (rd i) = Mz i + 3 * segLen l / 2 + 1 := by
    simp only [rdD, readSegs, hp, readD, Mz]
  obtain ⟨-, hA, -, -, hmain, -⟩ := l_startOk hok
  have hpm := (hmain haux).1
  change (rd i).p = Mz i - 1 at hpm
  obtain ⟨hAx, -, hK1⟩ := coordXScale (rd i) haux hA0
  change 1 ≤ Kz i at hK1
  change (rd i).A = pow2 (Kz i - 1) * xz i at hAx
  have hL : Lz i = Mz i - Kz i := rfl
  have hr1 : 1 ≤ r := by omega
  have hux : (rd i).A / pow2 (segLen l) = ux i := by
    unfold ux
    rw [hrl, hAx, show segLen l = Kz i - 1 + r by omega,
      lp_add (show 0 ≤ Kz i - 1 by omega) (show 0 ≤ r by omega)]
    exact Int.mul_ediv_mul_of_pos _ _ (lp_pos (by omega))
  have hr0 : 0 < pow2 r := lp_pos (by omega)
  have hulo : pow2 (Lz i - 4 - r) ≤ ux i := by
    unfold ux
    rw [hrl, Int.le_ediv_iff_mul_le hr0, ← lp_add (by omega) (by omega),
      show Lz i - 4 - r + r = Lz i - 4 by omega]
    exact hx.1
  have huhi : ux i ≤ pow2 (Lz i - r) := by
    unfold ux
    rw [hrl]
    refine Int.ediv_le_of_le_mul hr0 ?_
    rw [← lp_add (by omega) (by omega), show Lz i - r + r = Lz i by omega]
    exact hx.2
  have hu1 : 1 ≤ ux i := by
    have h1 : pow2 0 ≤ pow2 (Lz i - 4 - r) := lp_le (by omega)
    rw [show pow2 0 = 1 by decide] at h1
    omega
  have hAlo : pow2 (segLen l) ≤ (rd i).A := by
    have hQ : 0 < pow2 (segLen l) := lp_pos (by omega)
    have h1 := Int.ediv_mul_le (rd i).A (show pow2 (segLen l) ≠ 0 by omega)
    rw [hux] at h1
    have h2 := mul_le_mul_of_nonneg_right hu1 hQ.le
    linarith
  have hqM : segLen l + 2 ≤ Mz i := by omega
  have hqp : segLen l < (rd i).p := by omega
  obtain ⟨hread, -, hub⟩ := l_read hp hqM hqp hA hAlo
  rw [hux] at hread hub
  have he := l_readE hsegs hlast
  have he1 : pow2 (3 * segLen l / 2 + Kz i + 1) ≤ readE l ∧
      readE l ≤ pow2 (3 * segLen l / 2 + Kz i + 4) := by
    have hsum : segSum 3 l = pow2 (3 * segLen l / 2) * (pow2 (Kz i + 2) - 3) + segSum 1 t := by
      rw [← hkk]
      conv_lhs => rw [hl]
      rw [hl]
      rfl
    have hs := l_segSum ht 1 le_rfl (by norm_num)
    have heta := l_eta hlast
    unfold readE
    rw [hsum]
    obtain ⟨h, hh⟩ : ∃ h, h = 3 * segLen l / 2 := ⟨_, rfl⟩
    rw [← hh]
    have hh0 : 0 ≤ h := by omega
    have hrest : pow2 (5 * segLen t / 2 + 3) ≤ pow2 (h + Kz i + 2) := lp_le (by omega)
    have hk8 : pow2 3 ≤ pow2 (Kz i + 2) := lp_le (by omega)
    have h4 : pow2 2 ≤ pow2 (h + Kz i + 2) := lp_le (by omega)
    rw [show pow2 3 = 8 by decide] at hk8
    rw [show pow2 2 = 4 by decide] at h4
    have hprod : pow2 h * pow2 (Kz i + 2) = pow2 (h + Kz i + 2) := by
      rw [← lp_add hh0 (by omega), Int.add_assoc]
    have hlow : pow2 (h + Kz i + 1) ≤ pow2 h * (pow2 (Kz i + 2) - 3) := by
      rw [Int.add_assoc, lp_add hh0 (by omega)]
      have hk2 : pow2 (Kz i + 2) = 2 * pow2 (Kz i + 1) := lp_succ (by omega) (by omega)
      have h2 : pow2 2 ≤ pow2 (Kz i + 1) := lp_le (by omega)
      rw [show pow2 2 = 4 by decide] at h2
      exact mul_le_mul_of_nonneg_left (by omega) (lp_nonneg h)
    have hhigh : pow2 h * (pow2 (Kz i + 2) - 3) ≤ pow2 (h + Kz i + 2) := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left (by omega) (lp_nonneg h)
    have hfour : pow2 (h + Kz i + 4) = 4 * pow2 (h + Kz i + 2) := lp_two (by omega) (by omega)
    omega
  rw [hrq, hre, hrD, hrl]
  refine ⟨?_, ⟨hr1, hr12, by omega, hqe, hq2⟩, rfl, ⟨hulo, huhi, hu1, hub⟩, he1, he⟩
  rw [← hrD, ← hre, ← hrq]
  exact hread

private theorem l_main_blank {i : ℕ} (hinv : lMain i) (hlen : lengthOk i) :
    let D := rdD (rd i)
    let e := rdE (rd i)
    let Y := blankY D (ux i) e
    let f : ℤ := Nat.log2 Y.toNat
    (3 * pow2 (D - 3) ≤ Y ∧ Y ≤ 5 * pow2 (D - 3)) ∧ ux i < pow2 f ∧ Y + 1 < pow2 (f + 1) ∧
      ux i ≤ pow2 (D - 3) ∧ e ≤ pow2 (D - 3) ∧
      (zc i = 1 → f = D - 1 ∧ 0 < ux i - e / 2 ∧ pow2 (37 * Mz i) < (ux i - e / 2) ^ 50) ∧
      (zc i ≠ 1 → f = D - 2 ∧ Y ≤ pow2 (D - 1) - 2) := by
  intro D e Y f
  obtain ⟨hK0, hK1, -, hz1, hz2⟩ := l_K hinv
  obtain ⟨-, ⟨hr1, hr12, hq, hqe, hq2⟩, hD, ⟨hu, hu', hu1, -⟩, ⟨he1, he2⟩, he3, he4⟩ :=
    l_main_data hinv hlen
  have hM := hinv.2.2.2.1
  have hL : Lz i = Mz i - Kz i := rfl
  change D = _ at hD
  change _ ≤ e at he1 he3
  change e ≤ _ at he2 he4
  generalize rdQ (rd i) = q at *
  generalize rlen i = r at *
  have hD5 : 5 ≤ D := by omega
  have heD : e ≤ pow2 (D - 3) := le_trans he4 (lp_le (by omega))
  have huD : ux i ≤ pow2 (D - 3) := le_trans hu' (lp_le (by omega))
  have hP : pow2 2 ≤ pow2 (D - 3) := lp_le (by omega)
  rw [show pow2 2 = 4 by decide] at hP
  have h1 : pow2 (D - 1) = 4 * pow2 (D - 3) := lp_two (by omega) (by omega)
  have h2 : pow2 (D - 2) = 2 * pow2 (D - 3) := lp_succ (by omega) (by omega)
  have h0 : pow2 D = 8 * pow2 (D - 3) := lp_three (by omega) (by omega)
  have hY : Y = pow2 (D - 1) + ux i - (e + 1) / 2 := rfl
  have hYr : 3 * pow2 (D - 3) ≤ Y ∧ Y ≤ 5 * pow2 (D - 3) := by omega
  have hf : f = Nat.log2 Y.toNat := rfl
  have hmain :
      (zc i = 1 → f = D - 1 ∧ 0 < ux i - e / 2 ∧ pow2 (37 * Mz i) < (ux i - e / 2) ^ 50) ∧
        (zc i ≠ 1 → f = D - 2 ∧ Y ≤ pow2 (D - 1) - 2) := by
    constructor
    · intro hz
      have hz' := hz1 hz
      obtain ⟨b, hb⟩ : ∃ b, b = Lz i - r - 5 := ⟨_, rfl⟩
      have hb0 : 0 ≤ b := by omega
      have heb : e ≤ pow2 b := le_trans he2 (lp_le (by omega))
      have hub : 2 * pow2 b ≤ ux i := by
        have h3 : pow2 (Lz i - 4 - r) = 2 * pow2 b := lp_succ hb0 (by omega)
        omega
      have hbb : 0 < pow2 b := lp_pos hb0
      have hdiff : pow2 b ≤ ux i - e / 2 := by omega
      have hYD : pow2 (D - 1) ≤ Y := by omega
      refine ⟨?_, by omega, ?_⟩
      · rw [hf]
        refine lp_log_eq (by omega) hYD ?_
        rw [show D - 1 + 1 = D by omega]
        omega
      · refine lt_of_lt_of_le (lp_lt (show 0 ≤ b * 50 by omega) (by omega)) ?_
        exact lp_power (n := 50) hb0 hdiff (by push_cast; omega)
    · intro hz
      have hz' := hz2 hz
      have heb : pow2 (Lz i + 3) ≤ e := le_trans (lp_le (by omega)) he1
      have hub : ux i ≤ pow2 (Lz i) := le_trans hu' (lp_le (by omega))
      have h8 : pow2 (Lz i + 3) = 8 * pow2 (Lz i) := lp_three (by omega) rfl
      have h3 : pow2 2 ≤ pow2 (Lz i) := lp_le (by omega)
      rw [show pow2 2 = 4 by decide] at h3
      have hYD : Y ≤ pow2 (D - 1) - 2 := by omega
      refine ⟨?_, hYD⟩
      rw [hf]
      refine lp_log_eq (by omega) (by omega) ?_
      rw [show D - 2 + 1 = D - 1 by omega]
      omega
  have hff : ux i < pow2 f ∧ Y + 1 < pow2 (f + 1) := by
    by_cases hz : zc i = 1
    · rw [(hmain.1 hz).1, show D - 1 + 1 = D by omega]
      omega
    · rw [(hmain.2 hz).1, show D - 2 + 1 = D - 1 by omega]
      have := (hmain.2 hz).2
      omega
  exact ⟨hYr, hff.1, hff.2, huD, heD, hmain.1, hmain.2⟩

private def lStep18 (z z' : ReadingStart) : Prop :=
  let B2 :=
    match z.h with
    | .S => 2 * stL z
    | _ => 2 * stL z + 5 * stK z
  |2 * stL z' - (2 * stL z + 5 * stK z)| * 10 ^ 12 ≤ 60 * z.M ∧
    |4 * stK z' - 3 * B2| * 10 ^ 12 ≤ 120 * z.M

private def lAux (m : ℕ) (z : ReadingStart) : Prop :=
  pow2 z.M ≤ z.A ^ 4 ∧
    ((z.h = .S ∧ z.M = rdD (rd m) ∧ rdD (rd m) - 2 ≤ z.p ∧ z.p ≤ rdD (rd m) - 1) ∨
      (z.h = .H ∧ z.M = rdD (rd m) + 1 ∧ z.p = rdD (rd m) ∧ zc m = 1 ∧
        z.A = pow2 (rdD (rd m) - 1) + (ux m - rdE (rd m) / 2)))

private def lOut (z z' : ReadingStart) : Prop :=
  z'.aux = false ∧ lStep18 z z' ∧
    (pow2 (stL z' - 4) ≤ stX z' ∧ stX z' ≤ pow2 (stL z'))

private theorem l_main_step {i : ℕ} (hinv : lMain i) (hlen : lengthOk i) :
    ∃ z', next (rd i) = some z' ∧
      (lOut (rd i) z' ∨ (z'.aux = true ∧ (rd i).h = .blank ∧ lAux i z')) := by
  obtain ⟨hK0, hK1, -, -, -⟩ := l_K hinv
  obtain ⟨hread, ⟨hr1, hr12, hq, hqe, hq2⟩, hD, ⟨-, -, hu1, hul⟩, -, he3, he4⟩ :=
    l_main_data hinv hlen
  have hblank := l_main_blank hinv hlen
  obtain ⟨-, haux, hok, hM, -, -⟩ := hinv
  obtain ⟨-, -, -, -, hmain, -⟩ := l_startOk hok
  obtain ⟨hpm, hnH⟩ := hmain haux
  change (rd i).p = Mz i - 1 at hpm
  have hL : Lz i = Mz i - Kz i := rfl
  have hLz : stL (rd i) = Lz i := rfl
  have hKz : stK (rd i) = Kz i := rfl
  have hMz : (rd i).M = Mz i := rfl
  dsimp only at hblank
  generalize hDd : rdD (rd i) = D at *
  generalize hee : rdE (rd i) = e at *
  generalize rdQ (rd i) = q at *
  generalize rlen i = r at *
  have hD3 : 5 ≤ D := by omega
  have hqM : q + 6 ≤ Mz i := by omega
  rcases hh : (rd i).h with - | - | -
  · obtain ⟨hYr, huf, hYf, huD, heD, hz1, hz2⟩ := hblank
    have hraw : nextRaw (rd i) ⟨q, ux i, D, e⟩ =
        if 0 < blankY D (ux i) e ∧ ux i < pow2 (Nat.log2 (blankY D (ux i) e).toNat) ∧
            ((Nat.log2 (blankY D (ux i) e).toNat : ℤ) = D - 2 ∨
              (Nat.log2 (blankY D (ux i) e).toNat : ℤ) = D - 1) then
          if e % 2 = 0 then
            some ⟨D, blankY D (ux i) e + 1 - pow2 (Nat.log2 (blankY D (ux i) e).toNat), .S,
              (Nat.log2 (blankY D (ux i) e).toNat : ℤ), true⟩
          else if (Nat.log2 (blankY D (ux i) e).toNat : ℤ) = D - 1 then
            some ⟨D + 1, blankY D (ux i) e + 1, .H, D, true⟩
          else ret (D + 1) (2 * (pow2 D - blankY D (ux i) e - 1)) (3 * (D - 1) + 1)
        else none := by
      unfold nextRaw
      dsimp only
      rw [hh]
    have hY : blankY D (ux i) e = pow2 (D - 1) + ux i - (e + 1) / 2 := rfl
    have hfY := lp_log_le (Y := blankY D (ux i) e)
    generalize blankY D (ux i) e = Y at *
    generalize (Nat.log2 Y.toNat : ℤ) = f at *
    have hP : pow2 2 ≤ pow2 (D - 3) := lp_le (by omega)
    rw [show pow2 2 = 4 by decide] at hP
    have h1 : pow2 (D - 1) = 4 * pow2 (D - 3) := lp_two (by omega) (by omega)
    have h2 : pow2 (D - 2) = 2 * pow2 (D - 3) := lp_succ (by omega) (by omega)
    have h0 : pow2 D = 8 * pow2 (D - 3) := lp_three (by omega) (by omega)
    have hf : (zc i = 1 ∧ f = D - 1) ∨ (zc i ≠ 1 ∧ f = D - 2) := by
      by_cases hz : zc i = 1
      · exact Or.inl ⟨hz, (hz1 hz).1⟩
      · exact Or.inr ⟨hz, (hz2 hz).1⟩
    have hpow : zc i = 1 → pow2 (Mz i / 2) ≤ ux i - e / 2 := by
      intro hz
      obtain ⟨-, hpos, hbig⟩ := hz1 hz
      exact lp_root (n := 50) (by omega) (by omega) (by omega) (by push_cast; omega) hbig.le
    have hY0 : 0 < Y := by omega
    have hfY' := hfY hY0
    have hDf : D - 2 ≤ f ∧ f ≤ D - 1 := by omega
    rw [ite_eq_left ⟨hY0, huf, by omega⟩] at hraw
    by_cases hev : e % 2 = 0
    · rw [ite_eq_left hev] at hraw
      have hf1 : pow2 (f + 1) = 2 * pow2 f := lp_succ (by omega) rfl
      have hrange : startInRange ⟨D, Y + 1 - pow2 f, .S, f, true⟩ = true := by
        unfold startInRange
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        dsimp only
        omega
      refine ⟨_, l_next_intro hok hread hraw hrange, Or.inr ⟨rfl, rfl, ?_, ?_⟩⟩
      · dsimp only
        rcases hf with ⟨hz, hf⟩ | ⟨-, hf⟩
        · have ha := hpow hz
          have hA : pow2 (Mz i / 2) ≤ Y + 1 - pow2 f := by
            rw [hf]
            omega
          exact lp_power (n := 4) (by omega) hA (by push_cast; omega)
        · have hA : pow2 (D - 3) ≤ Y + 1 - pow2 f := by
            rw [hf]
            omega
          exact lp_power (n := 4) (by omega) hA (by push_cast; omega)
      · refine Or.inl ⟨rfl, ?_, ?_, ?_⟩ <;> rw [hDd]
        · exact hDf.1
        · exact hDf.2
    · rw [ite_eq_right hev] at hraw
      by_cases hf1 : f = D - 1
      · have hz : zc i = 1 := by omega
        rw [ite_eq_left hf1] at hraw
        have hA : Y + 1 = pow2 (D - 1) + (ux i - e / 2) := by omega
        have hrange : startInRange ⟨D + 1, Y + 1, .H, D, true⟩ = true := by
          unfold startInRange
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          dsimp only
          omega
        refine ⟨_, l_next_intro hok hread hraw hrange, Or.inr ⟨rfl, rfl, ?_, ?_⟩⟩
        · dsimp only
          have hB : pow2 (D - 1) ≤ Y + 1 := by
            rw [hf1] at hfY'
            omega
          exact lp_power (n := 4) (by omega) hB (by push_cast; omega)
        · refine Or.inr ⟨rfl, ?_, ?_, hz, ?_⟩
          · rw [hDd]
          · rw [hDd]
          · rw [hDd, hee]
            exact hA
      · rw [ite_eq_right hf1] at hraw
        have hz : zc i ≠ 1 := by
          intro hc
          exact hf1 (hz1 hc).1
        obtain ⟨-, hY2⟩ := hz2 hz
        have h3 : pow2 (D + 1 - 2) = 4 * pow2 (D - 3) := lp_two (by omega) (by omega)
        obtain ⟨z', hret, haz, hKz', hLz', hxz, hrange⟩ :=
          l_ret (d := D + 1) (v := 2 * (pow2 D - Y - 1)) (a := 3 * (D - 1) + 1)
            (by omega) (by omega) (by omega) (by omega)
        rw [hret] at hraw
        refine ⟨z', l_next_intro hok hread hraw hrange, Or.inl ⟨haz, ?_, hxz⟩⟩
        unfold lStep18
        rw [hh]
        dsimp only
        rw [hKz', hLz', hLz, hKz, hMz]
        constructor
        · exact l_absLe (by norm_num) (by omega) (by omega)
        · exact l_absLe (by norm_num) (by omega) (by omega)
  · obtain ⟨l, hld⟩ : ∃ l, l = (rd i).p - q := ⟨_, rfl⟩
    rw [← hld] at hul
    have hl : 1 ≤ l := by
      by_contra hc
      have h1 : pow2 l ≤ pow2 0 := lp_le (by omega)
      rw [show pow2 0 = 1 by decide] at h1
      omega
    have heD : e ≤ pow2 (D - 3) := le_trans he4 (lp_le (by omega))
    have h6 : 6 * pow2 l ≤ pow2 (D - 3) := by
      have h1 : pow2 (l + 3) ≤ pow2 (D - 3) := lp_le (by omega)
      have h2 : pow2 (l + 3) = 8 * pow2 l := lp_three (by omega) rfl
      have h3 := lp_nonneg l
      omega
    have h2 : pow2 (D - 2) = 2 * pow2 (D - 3) := lp_succ (by omega) (by omega)
    obtain ⟨z', hret, haz, hKz', hLz', hxz, hrange⟩ :=
      l_ret (d := D) (v := e + 2 * (3 * pow2 l - ux i - 1)) (a := 3 * (l + 1) + 1)
        (by omega) (by omega) (by omega) (by omega)
    have hraw : nextRaw (rd i) ⟨q, ux i, D, e⟩ = some z' := by
      unfold nextRaw
      dsimp only
      rw [hh, ← hld]
      exact hret
    refine ⟨z', l_next_intro hok hread hraw hrange, Or.inl ⟨haz, ?_, hxz⟩⟩
    unfold lStep18
    rw [hh]
    dsimp only
    rw [hKz', hLz', hLz, hKz, hMz]
    constructor
    · exact l_absLe (by norm_num) (by omega) (by omega)
    · exact l_absLe (by norm_num) (by omega) (by omega)
  · exact absurd hh hnH

private def lAuxInv (n : ℕ) : Prop :=
  ∃ m, n = m + 1 ∧ lMain m ∧ lengthOk m ∧ (rd m).h = .blank ∧ reading n = some (rd n) ∧
    (rd n).aux = true ∧ startOk (rd n) = true ∧ lAux m (rd n)

private theorem l_aux_M {m : ℕ} (hinv : lMain m) (hlen : lengthOk m) (hrel : lAux m (rd (m + 1))) :
    (rdD (rd m) ≤ Mz (m + 1) ∧ Mz (m + 1) ≤ rdD (rd m) + 1) ∧
      135 * Mz m < 100 * Mz (m + 1) ∧ Mz (m + 1) ≤ 2 * Mz m ∧
      (zc m = 0 → 189 * Mz m < 100 * Mz (m + 1)) := by
  obtain ⟨hK0, hK1, hz0, -, -⟩ := l_K hinv
  obtain ⟨-, ⟨hr1, hr12, hq, hqe, hq2⟩, hD, -, -, -⟩ := l_main_data hinv hlen
  have hM := hinv.2.2.2.1
  have hMa : rdD (rd m) ≤ Mz (m + 1) ∧ Mz (m + 1) ≤ rdD (rd m) + 1 := by
    have e : Mz (m + 1) = (rd (m + 1)).M := rfl
    rcases hrel.2 with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  refine ⟨hMa, by omega, by omega, ?_⟩
  intro hz
  have := hz0 hz
  omega

private theorem l_aux_data {m : ℕ} (hinv : lMain m) (hlen : lengthOk m)
    (hrd : reading (m + 1) = some (rd (m + 1))) (haux : (rd (m + 1)).aux = true)
    (hok : startOk (rd (m + 1)) = true) (hrel : lAux m (rd (m + 1))) (hlen' : lengthOk (m + 1)) :
    ∃ u, read (rd (m + 1)) = some ⟨rdQ (rd (m + 1)), u, rdD (rd (m + 1)), rdE (rd (m + 1))⟩ ∧
      (rlen (m + 1) = rdQ (rd (m + 1)) ∧ rdQ (rd (m + 1)) * 10 ^ 12 ≤ Mz (m + 1) ∧
        2 ≤ rdQ (rd (m + 1)) ∧ rdQ (rd (m + 1)) % 2 = 0 ∧
        rdQ (rd (m + 1)) < (rd (m + 1)).p) ∧
      rdD (rd (m + 1)) = Mz (m + 1) + 3 * rdQ (rd (m + 1)) / 2 + 1 ∧
      (u = (rd (m + 1)).A / pow2 (rdQ (rd (m + 1))) ∧ 1 ≤ u ∧
        u < pow2 ((rd (m + 1)).p - rdQ (rd (m + 1)))) ∧
      (1 ≤ rdE (rd (m + 1)) ∧
        rdE (rd (m + 1)) ≤ pow2 (5 * rdQ (rd (m + 1)) / 2 + 4)) := by
  obtain ⟨-, hMlo, -, -⟩ := l_aux_M hinv hlen hrel
  have hA4 := hrel.1
  have hM := hinv.2.2.2.1
  obtain ⟨z0, r, hz, hr, hr12⟩ := hlen'
  rw [hrd] at hz
  injection hz with hz
  subst hz
  change r * 10 ^ 12 ≤ Mz (m + 1) at hr12
  change pow2 (Mz (m + 1)) ≤ _ at hA4
  have hrl : rlen (m + 1) = r := by
    unfold rlen
    rw [hr, Option.getD_some]
  unfold stR stQ at hr
  rcases hp : parse (rd (m + 1)).A with - | ⟨l, u⟩
  · rw [hp] at hr
    cases hr
  rw [hp, haux] at hr
  simp only [Option.map_some, Option.some.injEq, ite_true] at hr
  obtain ⟨hA0, hsegs, hq, hqe, -, hlast, -⟩ := l_parse hp
  have hAlo : pow2 (segLen l) ≤ (rd (m + 1)).A :=
    lp_root (n := 4) hA0.le (by omega) (by omega) (by push_cast; omega) hA4
  have hrq : rdQ (rd (m + 1)) = segLen l := by simp only [rdQ, readSegs, hp]
  have hre : rdE (rd (m + 1)) = readE l := by simp only [rdE, readSegs, hp]
  have hrD : rdD (rd (m + 1)) = Mz (m + 1) + 3 * segLen l / 2 + 1 := by
    simp only [rdD, readSegs, hp, readD, Mz]
  obtain ⟨-, hA, hpm, -, -, -⟩ := l_startOk hok
  change Mz (m + 1) - 2 ≤ _ at hpm
  have hqM : segLen l + 2 ≤ Mz (m + 1) := by omega
  have hqp : segLen l < (rd (m + 1)).p := by omega
  obtain ⟨hread, hub1, hub2⟩ := l_read hp hqM hqp hA hAlo
  have he := l_readE hsegs hlast
  rw [hrq, hre] at hread
  rw [hrq, hre]
  exact ⟨_, hread, ⟨by omega, by omega, hq, hqe, hqp⟩, hrD, ⟨rfl, hub1, hub2⟩, he⟩

private theorem l_aux_step {m : ℕ} (hinv : lMain m) (hlen : lengthOk m)
    (hblank : (rd m).h = .blank) (hrd : reading (m + 1) = some (rd (m + 1)))
    (haux : (rd (m + 1)).aux = true) (hok : startOk (rd (m + 1)) = true)
    (hrel : lAux m (rd (m + 1))) (hlen' : lengthOk (m + 1)) :
    ∃ z', next (rd (m + 1)) = some z' ∧ lOut (rd m) z' := by
  obtain ⟨u, hread, ⟨-, hq12, hq2, hqe, hqp⟩, hDa, ⟨hu, hu1, hub⟩, he1, he2⟩ :=
    l_aux_data hinv hlen hrd haux hok hrel hlen'
  obtain ⟨hMD, hMlo, hMhi, -⟩ := l_aux_M hinv hlen hrel
  obtain ⟨hK0, hK1, -, -, -⟩ := l_K hinv
  obtain ⟨-, ⟨hr1, hr12, hq, hqme, hqm2⟩, hD, -, -, -⟩ := l_main_data hinv hlen
  have hbl := l_main_blank hinv hlen
  dsimp only at hbl
  have hM := hinv.2.2.2.1
  obtain ⟨-, hA, hpm, hpm', -, -⟩ := l_startOk hok
  have hrel' := hrel.2
  have hL : Lz m = Mz m - Kz m := rfl
  have hLz : stL (rd m) = Lz m := rfl
  have hKz : stK (rd m) = Kz m := rfl
  have hMz : (rd m).M = Mz m := rfl
  have hMz' : (rd (m + 1)).M = Mz (m + 1) := rfl
  rw [hMz'] at hpm hpm' hrel'
  generalize rdQ (rd (m + 1)) = q at *
  generalize hDd : rdD (rd (m + 1)) = D at *
  generalize hee : rdE (rd (m + 1)) = e at *
  generalize rlen m = r at *
  generalize rdQ (rd m) = qm at *
  generalize rdD (rd m) = Dm at *
  obtain ⟨l, hld⟩ : ∃ l, l = (rd (m + 1)).p - q := ⟨_, rfl⟩
  rw [← hld] at hub
  have hl : 1 ≤ l := by
    by_contra hc
    have h1 : pow2 l ≤ pow2 0 := lp_le (by omega)
    rw [show pow2 0 = 1 by decide] at h1
    omega
  have heD : e ≤ pow2 (D - 3) := le_trans he2 (lp_le (by omega))
  have h2 : pow2 (D - 2) = 2 * pow2 (D - 3) := lp_succ (by omega) (by omega)
  have hfin : ∀ v a, 0 < v → v ≤ 3 * pow2 (D - 2) → 2 ≤ a →
      nextRaw (rd (m + 1)) ⟨q, u, D, e⟩ = ret D v a →
      |2 * (D + 1 + a % 2) - (2 * Lz m + 5 * Kz m)| * 10 ^ 12 ≤ 60 * Mz m →
      |4 * (a / 2) - 3 * (2 * Lz m + 5 * Kz m)| * 10 ^ 12 ≤ 120 * Mz m →
      ∃ z', next (rd (m + 1)) = some z' ∧ lOut (rd m) z' := by
    intro v a hv0 hv ha hraw h18a h18b
    obtain ⟨z', hret, haz, hKz', hLz', hxz, hrange⟩ :=
      l_ret (d := D) (v := v) (a := a) (by omega) hv0 hv ha
    rw [hret] at hraw
    refine ⟨z', l_next_intro hok hread hraw hrange, haz, ?_, hxz⟩
    unfold lStep18
    rw [hblank]
    dsimp only
    rw [hKz', hLz', hLz, hKz, hMz]
    exact ⟨h18a, h18b⟩
  rcases hrel' with ⟨hh, hMa, hpa, hpb⟩ | ⟨hh, hMa, hpa, hz, hAa⟩
  · have h6 : 6 * pow2 l ≤ pow2 (D - 3) := by
      have h1 : pow2 (l + 3) ≤ pow2 (D - 3) := lp_le (by omega)
      have h3 : pow2 (l + 3) = 8 * pow2 l := lp_three (by omega) rfl
      have h4 := lp_nonneg l
      omega
    refine hfin (e + 2 * (3 * pow2 l - u - 1)) (3 * (l + 1) + 1) (by omega) (by omega)
      (by omega) ?_ ?_ ?_
    · unfold nextRaw
      dsimp only
      rw [hh, ← hld]
    · exact l_absLe (by norm_num) (by omega) (by omega)
    · exact l_absLe (by norm_num) (by omega) (by omega)
  · obtain ⟨-, -, -, -, -, hb1, -⟩ := hbl
    obtain ⟨-, hdp, hbig⟩ := hb1 hz
    have hdiff : pow2 q ≤ ux m - rdE (rd m) / 2 :=
      lp_root (n := 50) hdp.le (by omega) (by omega) (by push_cast; omega) hbig.le
    have hu2 : pow2 (l - 1) < u := by
      have hQ : 0 < pow2 q := lp_pos (by omega)
      have h1 : pow2 (l - 1) + 1 ≤ u := by
        rw [hu, Int.le_ediv_iff_mul_le hQ, add_mul, one_mul, ← lp_add (by omega) (by omega),
          show l - 1 + q = Dm - 1 by omega, hAa]
        omega
      omega
    have hll : pow2 l ≤ pow2 (D - 3) := lp_le (by omega)
    have hl2 : pow2 l = 2 * pow2 (l - 1) := lp_succ (by omega) (by omega)
    refine hfin (e + 2 * (pow2 l - u - 1)) (3 * l) (by omega) (by omega) (by omega) ?_ ?_ ?_
    · unfold nextRaw
      dsimp only
      rw [hh, ← hld]
      dsimp only
      rw [ite_eq_left hu2]
    · exact l_absLe (by norm_num) (by omega) (by omega)
    · exact l_absLe (by norm_num) (by omega) (by omega)

private theorem l_snd (p : ℕ × Mark) (a : ℕ) (m : Mark) (h : p = (a, m)) : p.2 = m := by
  subst h
  rfl

private theorem l_round_mark (j : ℕ) (h : (rd j).aux = false) : (roundInfo j).2 = (rd j).h := by
  cases j with
  | zero => exact l_snd _ _ _ roundInfo.eq_1
  | succ j =>
    rw [roundInfo]
    simp only [h, Bool.false_eq_true, ite_false]

private theorem l_zc_main (j : ℕ) (h : (rd j).aux = false) (h' : (rd (j + 1)).aux = false) :
    zc (j + 1) =
      match (rd j).h with
      | .S => zc j + 1
      | _ => 0 := by
  unfold zc
  rw [roundInfo]
  simp only [h', Bool.false_eq_true, ite_false]
  rw [l_round_mark j h]
  rfl

private theorem l_zc_aux (j : ℕ) (h : (rd (j + 1)).aux = true) : zc (j + 1) = zc j := by
  unfold zc
  rw [roundInfo]
  simp only [h, ite_true]

private theorem l_zc_after (m : ℕ) (h : (rd m).aux = false) (hb : (rd m).h = .blank)
    (h1 : (rd (m + 1)).aux = true) (h2 : (rd (m + 1 + 1)).aux = false) : zc (m + 1 + 1) = 0 := by
  have e : (roundInfo (m + 1)).2 = .blank := by
    rw [roundInfo]
    simp only [h1, ite_true]
    rw [l_round_mark m h, hb]
  unfold zc
  rw [roundInfo]
  simp only [h2, Bool.false_eq_true, ite_false]
  rw [e]

private theorem l_out_M {m : ℕ} {z' : ReadingStart} (hinv : lMain m) (hout : lOut (rd m) z') :
    10 ^ 31 < z'.M ∧ ((rd m).h = .S → 249 * Mz m < 100 * z'.M) ∧
      ((rd m).h = .blank → 339 * Mz m < 100 * z'.M) ∧
      ((rd m).h = .blank → zc m = 0 → 474 * Mz m < 100 * z'.M) := by
  obtain ⟨hK0, hK1, hz0, -, -⟩ := l_K hinv
  have hM := hinv.2.2.2.1
  have h18 := hout.2.1
  unfold lStep18 at h18
  dsimp only at h18
  have hLz : stL (rd m) = Mz m - Kz m := rfl
  have hKz : stK (rd m) = Kz m := rfl
  have hMz : (rd m).M = Mz m := rfl
  have hL' : stL z' = z'.M - stK z' := rfl
  rw [hLz, hKz, hMz, hL'] at h18
  obtain ⟨ha, hb⟩ := h18
  have ha' := l_ofAbsLe (by norm_num) ha
  rcases hh : (rd m).h with - | - | - <;> rw [hh] at hb <;> dsimp only at hb <;>
    have hb' := l_ofAbsLe (by norm_num) hb
  · refine ⟨by omega, nofun, fun _ ↦ by omega, fun _ hz ↦ ?_⟩
    have := hz0 hz
    omega
  · exact ⟨by omega, fun _ ↦ by omega, nofun, nofun⟩
  · exact ⟨by omega, nofun, nofun, nofun⟩

private theorem l_inv_start (n : ℕ) (hn : n = 0) : lMain n := by
  have h0 := initReading0
  rw [← hn] at h0
  obtain ⟨w, hw, haux, -, hL, hK⟩ := h0
  have hrange : pow2 (L0 - 4) ≤ stX w ∧ stX w < pow2 L0 := initX0Range w (hn ▸ hw)
  have hrd := l_rd hw
  obtain ⟨y, hy⟩ := l_reading_zero (hn ▸ hw)
  have hok := l_next_ok hy
  have hM : w.M = L0 + K0 := by
    unfold stL at hL
    omega
  have hzc : zc n = 0 := by
    rw [hn]
    unfold zc
    rw [roundInfo]
  unfold lMain Mz Lz Kz xz
  rw [hrd, hzc]
  refine ⟨hw, haux, hok, ?_, ?_, ?_⟩
  · rw [hM]
    unfold L0 K0
    norm_num
  · rw [hL]
    exact ⟨hrange.1, hrange.2.le⟩
  · unfold lRatio
    rw [hK, hM, show lamDen 0 = 5 by decide, show lamNum 0 = 3 by decide]
    unfold L0 K0
    exact l_absLt (by norm_num) (by norm_num) (by norm_num)

private theorem l_inv0 : lMain 0 := l_inv_start 0 rfl

private theorem l_inv_all (n : ℕ) (hb : bounded n) : lMain n ∨ lAuxInv n := by
  induction n with
  | zero => exact Or.inl l_inv0
  | succ n ih =>
    have hbn : bounded n := fun i hi ↦ hb i (by omega)
    have hlen : lengthOk n := hb n (by omega)
    rcases ih hbn with hm | ⟨m, hn, hm, hlm, hblank, hrd, haux, hok, hrel⟩
    · obtain ⟨hrd, haux, hok, hM, -, hr⟩ := id hm
      obtain ⟨z', hnext, hcase⟩ := l_main_step hm hlen
      have hrd' := l_reading_next hrd hnext
      have hok' := l_next_ok hnext
      have hz' := l_rd hrd'
      rcases hcase with hout | ⟨haux', hblank, hrel⟩
      · left
        have hM' := (l_out_M hm hout).1
        obtain ⟨haz, h18, hx⟩ := hout
        have haz' : (rd (n + 1)).aux = false := by rw [hz']; exact haz
        have hzc := l_zc_main n haux haz'
        have hnH := ((l_startOk hok).2.2.2.2.1 haux).2
        unfold lMain Mz Lz Kz xz
        rw [hz']
        refine ⟨hrd', haz, hok', hM', hx, ?_⟩
        have hsum : z'.M = stK z' + stL z' := by
          unfold stL
          omega
        rw [hzc, hsum]
        unfold lStep18 at h18
        dsimp only at h18
        have hLz : stL (rd n) = Mz n - Kz n := rfl
        have hKz : stK (rd n) = Kz n := rfl
        have hMz : (rd n).M = Mz n := rfl
        rw [hLz, hKz, hMz] at h18
        obtain ⟨ha, hbb⟩ := h18
        have hK0 := (l_K hm).1
        rcases hh : (rd n).h with - | - | - <;> rw [hh] at hbb <;> dsimp only at hbb ⊢
        · exact l_ratio_step_blank (Mz n) (Kz n) _ _ hM (by omega) ha hbb
        · exact l_ratio_step_S (zc n) (Mz n) (Kz n) _ _ hM hr ha hbb
        · exact absurd hh hnH
      · right
        refine ⟨n, rfl, hm, hlen, hblank, ?_⟩
        rw [hz']
        exact ⟨hrd', haux', hok', hrel⟩
    · subst hn
      left
      obtain ⟨z', hnext, hout⟩ := l_aux_step hm hlm hblank hrd haux hok hrel hlen
      have hrd' := l_reading_next hrd hnext
      have hok' := l_next_ok hnext
      have hz' := l_rd hrd'
      have hM' := (l_out_M hm hout).1
      obtain ⟨-, hauxm, -, hM, -, -⟩ := id hm
      obtain ⟨haz, h18, hx⟩ := hout
      have haz' : (rd (m + 1 + 1)).aux = false := by rw [hz']; exact haz
      have hzc := l_zc_after m hauxm hblank haux haz'
      unfold lMain Mz Lz Kz xz
      rw [hz']
      refine ⟨hrd', haz, hok', hM', hx, ?_⟩
      have hsum : z'.M = stK z' + stL z' := by
        unfold stL
        omega
      rw [hzc, hsum]
      unfold lStep18 at h18
      rw [hblank] at h18
      dsimp only at h18
      have hLz : stL (rd m) = Mz m - Kz m := rfl
      have hKz : stK (rd m) = Kz m := rfl
      have hMz : (rd m).M = Mz m := rfl
      rw [hLz, hKz, hMz] at h18
      obtain ⟨ha, hbb⟩ := h18
      have hK0 := (l_K hm).1
      exact l_ratio_step_blank (Mz m) (Kz m) _ _ hM (by omega) ha hbb

private theorem l_inv_main (n : ℕ) (hb : bounded n) (hm : isMain n) : lMain n := by
  rcases l_inv_all n hb with h | ⟨m, -, -, -, -, -, ha, -⟩
  · exact h
  · unfold isMain at hm
    rw [hm] at ha
    cases ha

private theorem l_inv_aux (n : ℕ) (hb : bounded n) (ha : (rd n).aux = true) : lAuxInv n := by
  rcases l_inv_all n hb with ⟨-, hm, -⟩ | h
  · rw [hm] at ha
    cases ha
  · exact h

theorem lenReal (n : ℕ) : bounded n → reading n ≠ none := by
  intro hb
  have h : reading n = some (rd n) := by
    rcases l_inv_all n hb with h | ⟨m, -, -, -, -, h, -⟩
    · exact h.1
    · exact h
  rw [h]
  exact Option.some_ne_none _

theorem lenM (n : ℕ) : bounded n → 10 ^ 31 < Mz n := by
  intro hb
  rcases l_inv_all n hb with h | ⟨m, hn, hm, hl, -, -, -, -, hrel⟩
  · exact h.2.2.2.1
  · subst hn
    have h := (l_aux_M hm hl hrel).2.1
    have hM := hm.2.2.2.1
    omega

theorem len17X (n : ℕ) :
    bounded n → isMain n → pow2 (Lz n - 4) ≤ xz n ∧ xz n ≤ pow2 (Lz n) :=
  fun hb hm ↦ (l_inv_main n hb hm).2.2.2.2.1

theorem len17Ratio (n : ℕ) :
    bounded n → isMain n →
      |Kz n * lamDen (zc n) - lamNum (zc n) * Mz n| * 10 ^ 9 < Mz n * lamDen (zc n) :=
  fun hb hm ↦ (l_inv_main n hb hm).2.2.2.2.2

theorem lenKRange (n : ℕ) :
    bounded n → isMain n →
      239 * Mz n < 1000 * Kz n ∧ 1000 * Kz n < 601 * Mz n ∧ 399 * Mz n < 1000 * Lz n := by
  intro hb hm
  have h := l_K (l_inv_main n hb hm)
  have hL : Lz n = Mz n - Kz n := rfl
  omega

private theorem l_aux_x {n : ℕ} (h : lAuxInv n) : pow2 (Mz n) ≤ xz n ^ 4 := by
  obtain ⟨m, -, -, -, -, -, ha, -, hA, -⟩ := h
  unfold xz stX
  rw [ha]
  exact hA

private theorem l_main_x {n : ℕ} (h : lMain n) : pow2 (Mz n) ≤ xz n ^ 4 := by
  have hK := l_K h
  have hM := h.2.2.2.1
  have hx := h.2.2.2.2.1.1
  have hL : Lz n = Mz n - Kz n := rfl
  exact lp_power (n := 4) (by omega) hx (by push_cast; omega)

theorem lenAuxX (n : ℕ) : bounded n → (rd n).aux = true → pow2 (Mz n) ≤ xz n ^ 4 :=
  fun hb ha ↦ l_aux_x (l_inv_aux n hb ha)

theorem lenAuxMain (n : ℕ) : bounded (n + 1) → (rd n).aux = true → isMain (n + 1) := by
  intro hb ha
  have hbn : bounded n := fun i hi ↦ hb i (by omega)
  obtain ⟨m, hn, hm, hl, hblank, hrd, haux, hok, hrel⟩ := l_inv_aux n hbn ha
  have hlen : lengthOk n := hb n (by omega)
  subst hn
  obtain ⟨z', hnext, hout⟩ := l_aux_step hm hl hblank hrd haux hok hrel hlen
  unfold isMain
  rw [l_rd (l_reading_next hrd hnext)]
  exact hout.1

theorem lenNextMain (i : ℕ) : bounded (i + 2) → isMain i → ∃ i', nextMain i i' := by
  intro hb hm
  have hbi : bounded i := fun j hj ↦ hb j (by omega)
  have hbs : bounded (i + 1) := fun j hj ↦ hb j (by omega)
  have hlen : lengthOk i := hb i (by omega)
  have hinv := l_inv_main i hbi hm
  obtain ⟨z', hnext, hcase⟩ := l_main_step hinv hlen
  have hrd' := l_reading_next hinv.1 hnext
  have hz' := l_rd hrd'
  rcases hcase with ⟨haux, -⟩ | ⟨haux, -⟩
  · refine ⟨i + 1, hm, ?_, ?_, Or.inl rfl⟩
    · unfold isMain
      rw [hz']
      exact haux
    · rw [hrd']
      exact Option.some_ne_none _
  · have ha : (rd (i + 1)).aux = true := by
      rw [hz']
      exact haux
    exact ⟨i + 2, hm, lenAuxMain (i + 1) hb ha, lenReal _ hb, Or.inr ⟨rfl, ha⟩⟩

private theorem l_facts (n : ℕ) (hb : bounded (n + 1)) :
    (∃ o, read (rd n) = some o) ∧ 1000 * rdQ (rd n) < 602 * Mz n ∧ rdQ (rd n) < (rd n).p ∧
      pow2 (Mz n) ≤ xz n ^ 4 ∧ rdE (rd n) ^ 4 < pow2 (4 * rdD (rd n) - Mz n) := by
  have hbn : bounded n := fun i hi ↦ hb i (by omega)
  have hlen : lengthOk n := hb n (by omega)
  have hfour : ∀ q M e : ℤ, 2 ≤ q → q % 2 = 0 → 10 ^ 31 < M → 1000 * q < 602 * M → 1 ≤ e →
      e ≤ pow2 (5 * q / 2 + 4) → e ^ 4 < pow2 (4 * (M + 3 * q / 2 + 1) - M) := by
    intro q M e hq hqe hM hqM he he'
    have h1 : e ^ 4 ≤ pow2 (5 * q / 2 + 4) ^ 4 := pow_le_pow_left₀ (by omega) he' 4
    rw [lp_pow (by omega)] at h1
    exact lt_of_le_of_lt h1 (lp_lt (by omega) (by push_cast; omega))
  rcases l_inv_all n hbn with hm | ha
  · have hK := l_K hm
    obtain ⟨hread, ⟨hr1, hr12, hq, hqe, hq2⟩, hD, -, -, he3, he4⟩ := l_main_data hm hlen
    obtain ⟨-, -, hok, hM, -, -⟩ := id hm
    have hpm := (l_startOk hok).2.2.1
    change Mz n - 2 ≤ _ at hpm
    have hqM : 1000 * rdQ (rd n) < 602 * Mz n := by omega
    refine ⟨⟨_, hread⟩, hqM, by omega, l_main_x hm, ?_⟩
    rw [hD]
    exact hfour _ _ _ hq2 hqe hM hqM he3 he4
  · have hx := l_aux_x ha
    obtain ⟨m, hn, hm, hl, -, hrd, haux, hok, hrel⟩ := ha
    subst hn
    obtain ⟨u, hread, ⟨-, hq12, hq2, hqe, hqp⟩, hD, -, he3, he4⟩ :=
      l_aux_data hm hl hrd haux hok hrel hlen
    have hMlo := (l_aux_M hm hl hrel).2.1
    have hM := hm.2.2.2.1
    have hqM : 1000 * rdQ (rd (m + 1)) < 602 * Mz (m + 1) := by omega
    refine ⟨⟨_, hread⟩, hqM, hqp, hx, ?_⟩
    rw [hD]
    exact hfour _ _ _ hq2 hqe (by omega) hqM he3 he4

theorem lenQ (n : ℕ) :
    bounded (n + 1) →
      1000 * rdQ (rd n) < 602 * Mz n ∧ rdQ (rd n) < (rd n).p ∧ pow2 (Mz n) ≤ xz n ^ 4 := by
  intro hb
  obtain ⟨-, h1, h2, h3, -⟩ := l_facts n hb
  exact ⟨h1, h2, h3⟩

theorem lenRead (n : ℕ) : bounded (n + 1) → ∃ o, read (rd n) = some o :=
  fun hb ↦ (l_facts n hb).1

theorem len19Upper (n : ℕ) :
    bounded (n + 1) → rdE (rd n) ^ 4 < pow2 (4 * rdD (rd n) - Mz n) :=
  fun hb ↦ (l_facts n hb).2.2.2.2

theorem len19Lower (n : ℕ) :
    bounded (n + 1) → isMain n → pow2 (3 * rdQ (rd n) / 2 + Kz n + 1) ≤ rdE (rd n) := by
  intro hb hm
  have hbn : bounded n := fun i hi ↦ hb i (by omega)
  have hlen : lengthOk n := hb n (by omega)
  obtain ⟨-, -, -, -, he, -⟩ := l_main_data (l_inv_main n hbn hm) hlen
  exact he.1

theorem lenF (n : ℕ) :
    bounded (n + 1) → isMain n → (rd n).h = .blank →
      let D := rdD (rd n)
      let Y := blankY D (ux n) (rdE (rd n))
      let f : ℤ := Nat.log2 Y.toNat
      0 < Y ∧ ux n < pow2 f ∧ Y + 1 < pow2 (f + 1) ∧
        (zc n = 1 → f = D - 1) ∧ (zc n ≠ 1 → f = D - 2) := by
  intro hb hm _ D Y f
  have hbn : bounded n := fun i hi ↦ hb i (by omega)
  have hlen : lengthOk n := hb n (by omega)
  have hinv := l_inv_main n hbn hm
  obtain ⟨hY, hu, hYf, -, -, h1, h2⟩ := l_main_blank hinv hlen
  obtain ⟨-, ⟨-, -, -, -, hq2⟩, hD, -⟩ := l_main_data hinv hlen
  have hM := hinv.2.2.2.1
  change D = _ at hD
  have hP : 0 < pow2 (D - 3) := lp_pos (by omega)
  have hY' : 3 * pow2 (D - 3) ≤ Y := hY.1
  exact ⟨by omega, hu, hYf, fun hz ↦ (h1 hz).1, fun hz ↦ (h2 hz).1⟩

theorem len20 (n : ℕ) :
    bounded (n + 1) → isMain n → (rd n).h = .blank → zc n = 1 →
      0 < ux n - rdE (rd n) / 2 ∧ pow2 (37 * Mz n) < (ux n - rdE (rd n) / 2) ^ 50 := by
  intro hb hm _ hz
  have hbn : bounded n := fun i hi ↦ hb i (by omega)
  have hlen : lengthOk n := hb n (by omega)
  obtain ⟨-, -, -, -, -, h1, -⟩ := l_main_blank (l_inv_main n hbn hm) hlen
  exact (h1 hz).2

theorem lenAuxH (n : ℕ) :
    bounded (n + 1) → (rd (n + 1)).aux = true → (rd (n + 1)).h = .H →
      pow2 (37 * Mz n) < ((rd (n + 1)).A - pow2 (rdD (rd n) - 1)) ^ 50 := by
  intro hb ha hh
  obtain ⟨m, hn, hm, hl, -, -, -, -, -, hrel⟩ := l_inv_aux (n + 1) hb ha
  obtain rfl : n = m := by omega
  rcases hrel with ⟨hh', -⟩ | ⟨-, -, -, hz, hA⟩
  · rw [hh'] at hh
    cases hh
  · obtain ⟨-, -, -, -, -, h1, -⟩ := l_main_blank hm hl
    have h := (h1 hz).2.2
    rw [hA, add_sub_cancel_left]
    exact h

theorem lenD (n : ℕ) :
    bounded (n + 1) → isMain n →
      |2 * rdD (rd n) - (2 * Lz n + 5 * Kz n)| ≤ 4 * rlen n + 4 := by
  intro hb hm
  have hbn : bounded n := fun i hi ↦ hb i (by omega)
  have hlen : lengthOk n := hb n (by omega)
  obtain ⟨-, ⟨hr1, -, hq, hqe, -⟩, hD, -⟩ := l_main_data (l_inv_main n hbn hm) hlen
  have hL : Lz n = Mz n - Kz n := rfl
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem l_main_next {i i' : ℕ} (hb : bounded i') (hn : nextMain i i') :
    lMain i ∧ lengthOk i ∧ lOut (rd i) (rd i') := by
  obtain ⟨hm, hm', -, hcase⟩ := hn
  have hlt : i < i' := by omega
  have hbi : bounded i := fun j hj ↦ hb j (by omega)
  have hlen : lengthOk i := hb i hlt
  have hinv := l_inv_main i hbi hm
  refine ⟨hinv, hlen, ?_⟩
  obtain ⟨z', hnext, hstep⟩ := l_main_step hinv hlen
  have hrd' := l_reading_next hinv.1 hnext
  have hz' := l_rd hrd'
  rcases hcase with hi | ⟨hi, ha⟩
  · subst hi
    rcases hstep with hout | ⟨haux, -⟩
    · rw [hz']
      exact hout
    · unfold isMain at hm'
      rw [hz', haux] at hm'
      cases hm'
  · subst hi
    have hbs : bounded (i + 1) := fun j hj ↦ hb j (by omega)
    have hlen' : lengthOk (i + 1) := hb (i + 1) (by omega)
    obtain ⟨m, hn, hmm, hl, hblank, hrda, haux, hok, hrel⟩ := l_inv_aux (i + 1) hbs ha
    obtain rfl : i = m := by omega
    obtain ⟨y, hy, hout⟩ := l_aux_step hmm hl hblank hrda haux hok hrel hlen'
    rw [show i + 2 = i + 1 + 1 from rfl, l_rd (l_reading_next hrda hy)]
    exact hout

theorem len18 (i i' : ℕ) :
    bounded i' → nextMain i i' →
      let B2 :=
        match (rd i).h with
        | .S => 2 * Lz i
        | _ => 2 * Lz i + 5 * Kz i
      |2 * Lz i' - (2 * Lz i + 5 * Kz i)| * 10 ^ 12 ≤ 60 * Mz i ∧
        |4 * Kz i' - 3 * B2| * 10 ^ 12 ≤ 120 * Mz i :=
  fun hb hn ↦ (l_main_next hb hn).2.2.2.1

theorem lenGrowth (i i' : ℕ) :
    bounded i' → nextMain i i' →
      ((rd i).h = .S → 249 * Mz i < 100 * Mz i') ∧
        ((rd i).h = .blank → 339 * Mz i < 100 * Mz i') ∧
        ((rd i).h = .blank → zc i = 0 → 474 * Mz i < 100 * Mz i') := by
  intro hb hn
  obtain ⟨hm, -, hout⟩ := l_main_next hb hn
  exact (l_out_M hm hout).2

theorem lenGrowthAux (i : ℕ) :
    bounded (i + 1) → (rd (i + 1)).aux = true →
      135 * Mz i < 100 * Mz (i + 1) ∧
        (bounded (i + 2) → 249 * Mz (i + 1) < 100 * Mz (i + 2)) := by
  intro hb ha
  obtain ⟨m, hn, hm, hl, hblank, hrd, haux, hok, hrel⟩ := l_inv_aux (i + 1) hb ha
  obtain rfl : i = m := by omega
  obtain ⟨hMD, hMlo, -, -⟩ := l_aux_M hm hl hrel
  refine ⟨hMlo, fun hb' ↦ ?_⟩
  have hlen : lengthOk (i + 1) := hb' (i + 1) (by omega)
  obtain ⟨y, hy, hout⟩ := l_aux_step hm hl hblank hrd haux hok hrel hlen
  have hrdy := l_rd (l_reading_next hrd hy)
  have hMy : Mz (i + 2) = y.M := by
    unfold Mz
    rw [show i + 2 = i + 1 + 1 from rfl, hrdy]
  rw [hMy]
  obtain ⟨hK0, hK1, -, -, -⟩ := l_K hm
  obtain ⟨-, ⟨hr1, hr12, hq, hqe, hq2⟩, hD, -⟩ := l_main_data hm hl
  have hM := hm.2.2.2.1
  have h18 := hout.2.1
  unfold lStep18 at h18
  rw [hblank] at h18
  dsimp only at h18
  have hLz : stL (rd i) = Mz i - Kz i := rfl
  have hKz : stK (rd i) = Kz i := rfl
  have hMz : (rd i).M = Mz i := rfl
  have hLy : stL y = y.M - stK y := rfl
  rw [hLz, hKz, hMz, hLy] at h18
  have h18a := l_ofAbsLe (by norm_num) h18.1
  have h18b := l_ofAbsLe (by norm_num) h18.2
  omega

theorem len21Step (i : ℕ) : bounded (i + 1) → 13 * Mz i ≤ 10 * Mz (i + 1) := by
  intro hb
  have hbi : bounded i := fun j hj ↦ hb j (by omega)
  have hlen : lengthOk i := hb i (by omega)
  have hMi := lenM i hbi
  rcases l_inv_all i hbi with hm | ⟨m, hn, -, -, -, -, haux, -⟩
  · obtain ⟨hrd, haux, hok, -, -, -⟩ := id hm
    obtain ⟨z', hnext, hcase⟩ := l_main_step hm hlen
    have hz' := l_rd (l_reading_next hrd hnext)
    have hMz : Mz (i + 1) = z'.M := by
      unfold Mz
      rw [hz']
    rcases hcase with hout | ⟨-, -, hrel⟩
    · obtain ⟨-, hS, hB, -⟩ := l_out_M hm hout
      have hnH := ((l_startOk hok).2.2.2.2.1 haux).2
      rcases hh : (rd i).h with - | - | -
      · have := hB hh
        omega
      · have := hS hh
        omega
      · exact absurd hh hnH
    · rw [← hz'] at hrel
      have := (l_aux_M hm hlen hrel).2.1
      omega
  · subst hn
    have h := (lenGrowthAux m hbi haux).2 hb
    change 249 * Mz (m + 1) < 100 * Mz (m + 1 + 1) at h
    omega

private def lWeight (j : ℕ) : ℤ :=
  if (rd j).aux then (if zc j = 0 then 107 else 123)
  else
    match (rd j).h with
    | .blank => if zc j = 0 then 100 else 81
    | _ => 100

private theorem l_weight_range (j : ℕ) : 81 ≤ lWeight j ∧ lWeight j ≤ 123 := by
  unfold lWeight
  cases (rd j).aux <;> cases (rd j).h <;> by_cases h : zc j = 0 <;> simp [h]

private theorem l_weight_main (j : ℕ) (ha : (rd j).aux = false) (hz : zc j = 0) :
    lWeight j = 100 := by
  unfold lWeight
  rw [ha, hz]
  cases (rd j).h <;> rfl

private theorem l_weight_step (j : ℕ) (hb : bounded (j + 1)) :
    2 * (lWeight j * Mz j) ≤ lWeight (j + 1) * Mz (j + 1) := by
  have hbj : bounded j := fun i hi ↦ hb i (by omega)
  have hlen : lengthOk j := hb j (by omega)
  have hMj := lenM j hbj
  have hw' := l_weight_range (j + 1)
  have hMn := lenM (j + 1) hb
  rcases l_inv_all j hbj with hm | ⟨m, hn, hm, hl, hblank, hrd, haux, hok, hrel⟩
  · obtain ⟨hrd, haux, hok, -, -, -⟩ := id hm
    obtain ⟨z', hnext, hcase⟩ := l_main_step hm hlen
    have hz' := l_rd (l_reading_next hrd hnext)
    have hMS : Mz (j + 1) = z'.M := by
      unfold Mz
      rw [hz']
    rcases hcase with hout | ⟨haux', hblank, hrel⟩
    · obtain ⟨-, hS, hB, hB0⟩ := l_out_M hm hout
      have hnH := ((l_startOk hok).2.2.2.2.1 haux).2
      have haz : (rd (j + 1)).aux = false := by
        rw [hz']
        exact hout.1
      have hzc := l_zc_main j haux haz
      rcases hh : (rd j).h with - | - | -
      · rw [hh] at hzc
        dsimp only at hzc
        have hw : lWeight (j + 1) = 100 := l_weight_main _ haz hzc
        have h1 := hB hh
        by_cases hz : zc j = 0
        · have h2 := hB0 hh hz
          have e : lWeight j = 100 := l_weight_main _ haux hz
          rw [hw, e]
          omega
        · have e : lWeight j = 81 := by
            unfold lWeight
            rw [haux, hh]
            simp [hz]
          rw [hw, e]
          omega
      · have h1 := hS hh
        have e : lWeight j = 100 := by
          unfold lWeight
          rw [haux, hh]
          rfl
        have h2 := mul_le_mul_of_nonneg_right hw'.1 (show 0 ≤ Mz (j + 1) by omega)
        rw [e]
        omega
      · exact absurd hh hnH
    · have haz : (rd (j + 1)).aux = true := by
        rw [hz']
        exact haux'
      rw [← hz'] at hrel
      obtain ⟨-, hMlo, -, hM0⟩ := l_aux_M hm hlen hrel
      have hzc := l_zc_aux j haz
      by_cases hz : zc j = 0
      · have h1 := hM0 hz
        have e1 : lWeight j = 100 := l_weight_main _ haux hz
        have e2 : lWeight (j + 1) = 107 := by
          unfold lWeight
          rw [haz, hzc, hz]
          rfl
        rw [e1, e2]
        omega
      · have e1 : lWeight j = 81 := by
          unfold lWeight
          rw [haux, hblank]
          simp [hz]
        have e2 : lWeight (j + 1) = 123 := by
          unfold lWeight
          rw [haz, hzc]
          simp [hz]
        rw [e1, e2]
        omega
  · subst hn
    obtain ⟨y, hy, hout⟩ := l_aux_step hm hl hblank hrd haux hok hrel hlen
    have hy' := l_rd (l_reading_next hrd hy)
    have h := (lenGrowthAux m hbj haux).2 hb
    change 249 * Mz (m + 1) < 100 * Mz (m + 1 + 1) at h
    have haz : (rd (m + 1 + 1)).aux = false := by
      rw [hy']
      exact hout.1
    have hauxm := hm.2.1
    have hw : lWeight (m + 1 + 1) = 100 :=
      l_weight_main _ haz (l_zc_after m hauxm hblank haux haz)
    have hwm := (l_weight_range (m + 1)).2
    have h1 := mul_le_mul_of_nonneg_right hwm (show 0 ≤ Mz (m + 1) by omega)
    rw [hw]
    omega

theorem len21 (i n : ℕ) : bounded (i + n) → 2 ^ n * Mz i ≤ 10 * Mz (i + n) := by
  intro hb
  have hpot : ∀ n, bounded (i + n) → 2 ^ n * (lWeight i * Mz i) ≤ lWeight (i + n) * Mz (i + n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      exact le_rfl
    | succ n ih =>
      intro hb
      have hbn : bounded (i + n) := fun j hj ↦ hb j (by omega)
      have h1 := ih hbn
      have h2 := l_weight_step (i + n) hb
      rw [pow_succ', mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
  have hbi : bounded i := fun j hj ↦ hb j (by omega)
  have hMi := lenM i hbi
  have hMn := lenM _ hb
  have hwi := (l_weight_range i).1
  have hwn := (l_weight_range (i + n)).2
  have hp : (0 : ℤ) ≤ 2 ^ n := by positivity
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hwi (show 0 ≤ Mz i by omega)) hp
  have h2 := mul_le_mul_of_nonneg_right hwn (show 0 ≤ Mz (i + n) by omega)
  have h3 := hpot n hb
  have h4 : (2 : ℤ) ^ n * (81 * Mz i) = 81 * (2 ^ n * Mz i) := by ring
  omega

end BusyBeaver.BB6.W28
