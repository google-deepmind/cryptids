/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines

/-!
# Choice-Free Arithmetic Bridge for `beal_102` (`Cryptids.Beal102.Arith`)

Defines the computable recursive power predicate `isPow3 : ℕ → Bool` matching the base/exponent
search of `beal_102` (`hasExpFrom` and `hasBaseFrom`), proves `isPow3 n = true ↔ IsPow3 n`
(`∃ b e : ℕ, 0 < b ∧ 3 ≤ e ∧ b ^ e = n`), and establishes the constructive (`Classical.choice`-free)
equivalence between 3-power coprime splits `Pow3Split S` and 6-tuple counterexamples to
`BealConjecture`.
-/

@[expose] public section

namespace ConjectureMachines.Beal102

/-- `n` is a perfect `e`-th power for some base `b > 0` and exponent `e ≥ 3`. -/
def IsPow3 (n : ℕ) : Prop :=
  ∃ b e : ℕ, 0 < b ∧ 3 ≤ e ∧ b ^ e = n

/-- Exponent scan from `e` upwards with fuel: tests whether some `e' ≥ e` satisfies
`b ^ e' = n` and `3 ≤ e'`, stopping as soon as `n < b ^ e'`. -/
def hasExpFrom (n b e : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if b ^ e == n then decide (3 ≤ e)
    else if n < b ^ e then false
    else hasExpFrom n b (e + 1) fuel

@[simp] theorem hasExpFrom_zero (n b e : ℕ) : hasExpFrom n b e 0 = false := rfl

theorem hasExpFrom_succ (n b e fuel : ℕ) :
    hasExpFrom n b e (fuel + 1) =
      if b ^ e == n then decide (3 ≤ e)
      else if n < b ^ e then false
      else hasExpFrom n b (e + 1) fuel := rfl

/-- Base scan from `b` upwards with fuel: stops all bases as soon as `n < b ^ 2`, otherwise tests
`hasExpFrom n b 1 n` and advances to `b + 1`. -/
def hasBaseFrom (n b : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < b ^ 2 then false
    else if hasExpFrom n b 1 n then true
    else hasBaseFrom n (b + 1) fuel

@[simp] theorem hasBaseFrom_zero (n b : ℕ) : hasBaseFrom n b 0 = false := rfl

theorem hasBaseFrom_succ (n b fuel : ℕ) :
    hasBaseFrom n b (fuel + 1) =
      if n < b ^ 2 then false
      else if hasExpFrom n b 1 n then true
      else hasBaseFrom n (b + 1) fuel := rfl

/-- Computable Boolean decider for `IsPow3 n` (`0` `Classical.choice`). -/
def isPow3 (n : ℕ) : Bool :=
  if n == 1 then true
  else if n < 2 then false
  else hasBaseFrom n 2 n

theorem two_pow_gt_self (e : ℕ) : e < 2 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ]
    omega

theorem base_pow_gt_exp {b : ℕ} (hb : 2 ≤ b) (e : ℕ) : e < b ^ e :=
  Nat.lt_of_lt_of_le (two_pow_gt_self e) (Nat.pow_le_pow_left hb e)

theorem hasExpFrom_sound {n b e fuel : ℕ}
    (h : hasExpFrom n b e fuel = true) : ∃ e' : ℕ, e ≤ e' ∧ 3 ≤ e' ∧ b ^ e' = n := by
  induction fuel generalizing e with
  | zero => cases h
  | succ fuel ih =>
    rw [hasExpFrom_succ] at h
    by_cases heq : b ^ e = n
    · simp only [beq_iff_eq.mpr heq, ↓reduceIte, decide_eq_true_eq] at h
      exact ⟨e, le_rfl, h, heq⟩
    · have hneq : (b ^ e == n) = false := beq_eq_false_iff_ne.mpr heq
      rw [hneq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hgt : n < b ^ e
      · simp [hgt] at h
      · simp only [hgt, ↓reduceIte] at h
        obtain ⟨e', he', he3, hpow⟩ := ih h
        exact ⟨e', by omega, he3, hpow⟩

private theorem pow_lt_pow_succ {b e : ℕ} (hb : 2 ≤ b) : b ^ e < b ^ (e + 1) := by
  have h1 : 0 < b ^ e := Nat.pow_pos (by omega)
  have h2 : b ^ e * 2 ≤ b ^ e * b := Nat.mul_le_mul (Nat.le_refl _) hb
  rw [Nat.pow_succ]
  omega

private theorem pow_lt_pow_of_lt {b e₁ e₂ : ℕ} (hb : 2 ≤ b) (hlt : e₁ < e₂) :
    b ^ e₁ < b ^ e₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, e₂ = e₁ + (d + 1) := ⟨e₂ - e₁ - 1, by omega⟩
  induction d with
  | zero => exact pow_lt_pow_succ hb
  | succ d ih =>
    rw [show e₁ + (d + 1 + 1) = (e₁ + (d + 1)) + 1 by omega]
    exact Nat.lt_trans (ih (by omega)) (pow_lt_pow_succ hb)

theorem hasExpFrom_complete {n b e e' fuel : ℕ} (hb : 2 ≤ b)
    (hle : e ≤ e') (he3 : 3 ≤ e') (hpow : b ^ e' = n) (hfuel : e' - e + 1 ≤ fuel) :
    hasExpFrom n b e fuel = true := by
  induction fuel generalizing e with
  | zero => omega
  | succ fuel ih =>
    rw [hasExpFrom_succ]
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rw [beq_iff_eq.mpr hpow, ite_eq_left rfl, decide_eq_true he3]
    · have hlt_pow : b ^ e < b ^ e' := pow_lt_pow_of_lt hb hlt
      have hne : (b ^ e == n) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hng : ¬ (n < b ^ e) := by omega
      rw [hne, ite_eq_right Bool.false_ne_true, ite_eq_right hng]
      exact ih (by omega) (by omega)

theorem hasBaseFrom_sound {n b fuel : ℕ} (hb : 2 ≤ b)
    (h : hasBaseFrom n b fuel = true) : ∃ b' e' : ℕ, b ≤ b' ∧ 3 ≤ e' ∧ b' ^ e' = n := by
  induction fuel generalizing b with
  | zero => cases h
  | succ fuel ih =>
    rw [hasBaseFrom_succ] at h
    by_cases hgt : n < b ^ 2
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases hexp : hasExpFrom n b 1 n with
      | true =>
        obtain ⟨e', -, he3, hpow⟩ := hasExpFrom_sound hexp
        exact ⟨b, e', le_rfl, he3, hpow⟩
      | false =>
        rw [hexp] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b', e', hb', he3, hpow⟩ := ih (by omega) h
        exact ⟨b', e', by omega, he3, hpow⟩

theorem hasBaseFrom_complete {n b b' e' fuel : ℕ} (hb : 2 ≤ b)
    (hle : b ≤ b') (he3 : 3 ≤ e') (hpow : b' ^ e' = n) (hfuel : b' - b + 1 ≤ fuel) :
    hasBaseFrom n b fuel = true := by
  induction fuel generalizing b with
  | zero => omega
  | succ fuel ih =>
    rw [hasBaseFrom_succ]
    have hb2_le : b ^ 2 ≤ n := by
      have h1 : b ^ 2 ≤ b' ^ 2 := Nat.pow_le_pow_left hle 2
      have h2 : b' ^ 2 ≤ b' ^ e' := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hng : ¬ (n < b ^ 2) := by omega
    simp only [hng, ↓reduceIte]
    cases hexp : hasExpFrom n b 1 n with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exfalso
        have he_lt : e' < n := by
          rw [← hpow]
          exact base_pow_gt_exp hb e'
        have htrue := hasExpFrom_complete hb (e := 1) (fuel := n) (by omega) he3 hpow (by omega)
        rw [htrue] at hexp
        cases hexp
      · exact ih (by omega) hlt (by omega)

/-- Exact equivalence between computable `isPow3 n = true` and `IsPow3 n`. -/
theorem isPow3_eq_true_iff (n : ℕ) : isPow3 n = true ↔ IsPow3 n := by
  unfold isPow3
  by_cases hn1 : n = 1
  · subst hn1
    simp only [beq_self_eq_true, ↓reduceIte, true_iff]
    exact ⟨1, 3, by omega, by omega, rfl⟩
  · have hne1 : (n == 1) = false := beq_eq_false_iff_ne.mpr hn1
    rw [hne1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hn0 : n < 2
    · have hn_zero : n = 0 := by omega
      subst hn_zero
      simp only [Nat.zero_lt_succ, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨b, e, hb, -, hpow⟩
      have : 0 < b ^ e := Nat.pow_pos hb
      omega
    · simp only [hn0, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨b, e, hb, he3, hpow⟩ := hasBaseFrom_sound (by omega) h
        exact ⟨b, e, by omega, he3, hpow⟩
      · rintro ⟨b, e, hb0, he3, hpow⟩
        have hb2 : 2 ≤ b := by
          by_cases hb1 : b = 1
          · subst hb1; simp at hpow; omega
          · omega
        have hb_lt_n : b < n := by
          rw [← hpow]
          have h1 : b ^ 1 < b ^ e := pow_lt_pow_of_lt hb2 (by omega)
          rw [Nat.pow_one] at h1
          exact h1
        exact hasBaseFrom_complete (by omega) hb2 he3 hpow (by omega)

/-! ## Coprime 3-Power Splits and Beal Counterexamples -/

/-- A valid coprime 3-power split `(U, V)` of stage `S = U + V` (`V` scanned `1 .. S - 1`). -/
def IsBealSplit (S V : ℕ) : Bool :=
  (0 < V) && (V < S) && isPow3 S && isPow3 V && isPow3 (S - V) && (Nat.gcd (S - V) V == 1)

/-- Stage `S` admits a coprime 3-power split `S = U + V`. -/
def HasBealSplit (S : ℕ) : Prop :=
  ∃ V : ℕ, IsBealSplit S V = true

/-- Bounded decidable check for `HasBealSplit S` scanning `V = 1, ..., S - 1`. -/
def hasBealSplitFrom (S V : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if S ≤ V then false
    else if IsBealSplit S V then true
    else hasBealSplitFrom S (V + 1) fuel

@[simp] theorem hasBealSplitFrom_zero (S V : ℕ) : hasBealSplitFrom S V 0 = false := rfl

theorem hasBealSplitFrom_succ (S V fuel : ℕ) :
    hasBealSplitFrom S V (fuel + 1) =
      if S ≤ V then false
      else if IsBealSplit S V then true
      else hasBealSplitFrom S (V + 1) fuel := rfl

def hasBealSplitBool (S : ℕ) : Bool :=
  hasBealSplitFrom S 1 S

theorem hasBealSplitFrom_eq_true_iff (S V fuel : ℕ) (hfuel : S - V ≤ fuel) :
    hasBealSplitFrom S V fuel = true ↔ ∃ V' : ℕ, V ≤ V' ∧ V' < S ∧ IsBealSplit S V' = true := by
  induction fuel generalizing V with
  | zero =>
    rw [hasBealSplitFrom_zero]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    rintro V' ⟨h1, h2, _⟩
    omega
  | succ fuel ih =>
    rw [hasBealSplitFrom_succ]
    by_cases hge : S ≤ V
    · simp only [hge, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
      rintro V' ⟨h1, h2, _⟩
      omega
    · simp only [hge, ↓reduceIte]
      cases hsp : IsBealSplit S V with
      | true =>
        simp only [↓reduceIte, true_iff]
        exact ⟨V, le_rfl, by omega, hsp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (V + 1) (by omega)]
        constructor
        · rintro ⟨V', h1, h2, h3⟩
          exact ⟨V', by omega, h2, h3⟩
        · rintro ⟨V', h1, h2, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
          · rw [h3] at hsp; cases hsp
          · exact ⟨V', by omega, h2, h3⟩

theorem hasBealSplitBool_eq_true_iff (S : ℕ) :
    hasBealSplitBool S = true ↔ HasBealSplit S := by
  unfold hasBealSplitBool HasBealSplit
  rw [hasBealSplitFrom_eq_true_iff S 1 S (by omega)]
  constructor
  · rintro ⟨V, -, -, h⟩
    exact ⟨V, h⟩
  · rintro ⟨V, h⟩
    have hparts := h
    unfold IsBealSplit at hparts
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
    exact ⟨V, by omega, hparts.1.1.1.1.2, h⟩

/-- Choice-free GCD bridge: if `A ^ x + B ^ y = C ^ z` with `x, y ≥ 1` and
`Nat.gcd A (Nat.gcd B C) = 1`, then `Nat.gcd (A ^ x) (B ^ y) = 1`. -/
theorem gcd_pow_eq_one_of_beal {A B C x y z : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hEq : A ^ x + B ^ y = C ^ z)
    (hg : Nat.gcd A (Nat.gcd B C) = 1) :
    Nat.gcd (A ^ x) (B ^ y) = 1 := by
  let g := Nat.gcd A B
  have hgC : Nat.Coprime g C := by
    unfold Nat.Coprime g
    rw [Nat.gcd_assoc]
    exact hg
  have hgCz : Nat.Coprime g (C ^ z) := hgC.pow_right z
  have hdA : g ∣ A ^ x := dvd_pow (Nat.gcd_dvd_left A B) (by omega)
  have hdB : g ∣ B ^ y := dvd_pow (Nat.gcd_dvd_right A B) (by omega)
  have hdCz : g ∣ C ^ z := hEq ▸ Nat.dvd_add hdA hdB
  have hg_dvd : g ∣ Nat.gcd g (C ^ z) := Nat.dvd_gcd (dvd_refl g) hdCz
  rw [hgCz.gcd_eq_one] at hg_dvd
  have hAB : Nat.Coprime A B := Nat.dvd_one.mp hg_dvd
  exact ((hAB.pow_left x).pow_right y).gcd_eq_one

/-- Exact choice-free equivalence between `∃ S ≥ 2, HasBealSplit S` and the existence of a 6-tuple
counterexample to `BealConjecture`. -/
theorem exists_hasBealSplit_iff_exists_counterexample :
    (∃ S : ℕ, 2 ≤ S ∧ HasBealSplit S) ↔
      (∃ A B C x y z : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧
        A ^ x + B ^ y = C ^ z ∧ Nat.gcd A (Nat.gcd B C) = 1) := by
  constructor
  · rintro ⟨S, _, V, hsp⟩
    unfold IsBealSplit at hsp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsp
    rcases hsp with ⟨⟨⟨⟨⟨hV0, hVS⟩, hS3⟩, hV3⟩, hU3⟩, hgcd⟩
    obtain ⟨C, z, hC, hz, hCz⟩ := (isPow3_eq_true_iff S).mp hS3
    obtain ⟨B, y, hB, hy, hBy⟩ := (isPow3_eq_true_iff V).mp hV3
    obtain ⟨A, x, hA, hx, hAx⟩ := (isPow3_eq_true_iff (S - V)).mp hU3
    refine ⟨A, B, C, x, y, z, hA, hB, hC, hx, hy, hz, ?_, ?_⟩
    · rw [hAx, hBy, hCz]; omega
    · let g := Nat.gcd A (Nat.gcd B C)
      have hgA : g ∣ A := Nat.gcd_dvd_left A (Nat.gcd B C)
      have hgB : g ∣ B := Nat.dvd_trans (Nat.gcd_dvd_right A (Nat.gcd B C)) (Nat.gcd_dvd_left B C)
      have hgU : g ∣ S - V := hAx ▸ dvd_pow hgA (by omega)
      have hgV : g ∣ V := hBy ▸ dvd_pow hgB (by omega)
      have hg1 : g ∣ 1 := hgcd ▸ Nat.dvd_gcd hgU hgV
      exact Nat.dvd_one.mp hg1
  · rintro ⟨A, B, C, x, y, z, hA, hB, _, hx, hy, hz, hEq, hgcd⟩
    have hUpos : 0 < A ^ x := Nat.pow_pos hA
    have hVpos : 0 < B ^ y := Nat.pow_pos hB
    refine ⟨C ^ z, by omega, B ^ y, ?_⟩
    unfold IsBealSplit
    have hS3 : isPow3 (C ^ z) = true := (isPow3_eq_true_iff _).mpr ⟨C, z, by omega, hz, rfl⟩
    have hV3 : isPow3 (B ^ y) = true := (isPow3_eq_true_iff _).mpr ⟨B, y, hB, hy, rfl⟩
    have hsub : C ^ z - B ^ y = A ^ x := by omega
    have hU3 : isPow3 (C ^ z - B ^ y) = true := by
      rw [hsub]; exact (isPow3_eq_true_iff _).mpr ⟨A, x, hA, hx, rfl⟩
    have hgUV : Nat.gcd (C ^ z - B ^ y) (B ^ y) = 1 := by
      rw [hsub]; exact gcd_pow_eq_one_of_beal (by omega) (by omega) hEq hgcd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hVpos, by omega⟩, hS3⟩, hV3⟩, hU3⟩, hgUV⟩

end ConjectureMachines.Beal102
