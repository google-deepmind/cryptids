module

public import BusyBeaver.BB6.W28.High
import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace BusyBeaver.BB6.W28

def stops (i : ℕ) (num den L : ℤ) : Prop := ∃ b, posB i = some b ∧ den * b < num * L

def head33 (t : ℕ) : Prop := 100 * cpos (t + 100) ≤ 79 * Lz t

private theorem hdPow2Of {n : ℤ} (h : 0 ≤ n) : pow2 n = 2 ^ n.toNat := ite_eq_left h

private theorem hdPow2Nat (n : ℕ) : pow2 n = 2 ^ n := by
  rw [hdPow2Of (Int.natCast_nonneg n), Int.toNat_natCast]

private theorem hdPow2Nonneg (n : ℤ) : 0 ≤ pow2 n := by
  unfold pow2
  split_ifs <;> positivity

private theorem hdPow2Pos {n : ℤ} (h : 0 ≤ n) : 0 < pow2 n := by
  rw [hdPow2Of h]
  positivity

private theorem hdPow2Add {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pow2 (a + b) = pow2 a * pow2 b := by
  rw [hdPow2Of ha, hdPow2Of hb, hdPow2Of (add_nonneg ha hb), Int.toNat_add ha hb, pow_add]

private theorem hdPow2Mono {a b : ℤ} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  by_cases ha : 0 ≤ a
  · rw [hdPow2Of ha, hdPow2Of (ha.trans h)]
    exact pow_le_pow_right₀ (by norm_num) (Int.toNat_le_toNat h)
  · have e : pow2 a = 0 := ite_eq_right ha
    rw [e]
    exact hdPow2Nonneg b

private theorem hdPow2Succ {a : ℤ} (h : 0 ≤ a) : pow2 (a + 1) = 2 * pow2 a := by
  rw [hdPow2Add h (by norm_num), mul_comm]
  rfl

private theorem hdPow2Dvd {a b : ℤ} (ha : 0 ≤ a) (h : a ≤ b) : pow2 a ∣ pow2 b := by
  rw [hdPow2Of ha, hdPow2Of (ha.trans h)]
  exact pow_dvd_pow 2 (Int.toNat_le_toNat h)

private theorem hdLtPow2 {n : ℤ} (h : 0 ≤ n) : n < pow2 n := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [hdPow2Nat]
  exact_mod_cast Nat.lt_two_pow_self

private def hdBits (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private theorem hdOnesNat (n : ℕ) : ones n = hdBits n := by
  unfold ones hdBits
  rw [Int.toNat_natCast]

private theorem hdBitsRec (n : ℕ) : hdBits n = n % 2 + hdBits (n / 2) := by
  rcases n.eq_zero_or_pos with h | h
  · subst h
    simp [hdBits]
  · unfold hdBits
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

private theorem hdBitsSplit (n : ℕ) :
    ∀ m q, m < 2 ^ n → hdBits (m + 2 ^ n * q) = hdBits m + hdBits q := by
  induction n with
  | zero =>
    intro m q hm
    obtain rfl : m = 0 := by omega
    simp [hdBits]
  | succ n ih =>
    intro m q hm
    have e : 2 ^ (n + 1) * q = 2 * (2 ^ n * q) := by ring
    have e' : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h1 : (m + 2 ^ (n + 1) * q) % 2 = m % 2 := by omega
    have h2 : (m + 2 ^ (n + 1) * q) / 2 = m / 2 + 2 ^ n * q := by omega
    rw [hdBitsRec (m + _), h1, h2, ih (m / 2) q (by omega), hdBitsRec m]
    omega

private theorem hdBitsPow2Sub (n : ℕ) : hdBits (2 ^ n - 1) = n := by
  induction n with
  | zero => simp [hdBits]
  | succ n ih =>
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have p : 0 < 2 ^ n := by positivity
    have h1 : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
    have h2 : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
    rw [hdBitsRec, h1, h2, ih]
    omega

private theorem hdBitsLt (n : ℕ) : ∀ m, m < 2 ^ n → hdBits m ≤ n := by
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simp [hdBits]
  | succ n ih =>
    intro m hm
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have := ih (m / 2) (by omega)
    rw [hdBitsRec]
    omega

private theorem hdOnesNonneg (a : ℤ) : 0 ≤ ones a := Int.natCast_nonneg _

private theorem hdOnesSplit {n m q : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hm' : m < pow2 n)
    (hq : 0 ≤ q) : ones (m + pow2 n * q) = ones m + ones q := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  rw [hdPow2Nat] at hm' ⊢
  have h : m < 2 ^ n := by exact_mod_cast hm'
  have e : (m : ℤ) + 2 ^ n * (q : ℤ) = ((m + 2 ^ n * q : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e, hdOnesNat, hdOnesNat, hdOnesNat, hdBitsSplit n m q h]
  push_cast
  ring

private theorem hdOnesZero : ones 0 = 0 := by
  have := hdOnesNat 0
  simpa [hdBits] using this

private theorem hdOnesOne : ones 1 = 1 := by
  have := hdOnesNat 1
  simpa [hdBits] using this

private theorem hdOnesShift {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    ones (pow2 n * m) = ones m := by
  have h := hdOnesSplit (m := 0) hn le_rfl (hdPow2Pos hn) hm
  rwa [zero_add, hdOnesZero, zero_add] at h

private theorem hdOnesDouble {a : ℤ} (h : 0 ≤ a) : ones (2 * a) = ones a := by
  have e : pow2 1 = 2 := rfl
  rw [← e]
  exact hdOnesShift (by norm_num) h

private theorem hdOnesSucc {a : ℤ} (h : 0 ≤ a) : ones (2 * a + 1) = ones a + 1 := by
  have e : pow2 1 = 2 := rfl
  have s := hdOnesSplit (n := 1) (m := 1) (q := a) (by norm_num) (by norm_num)
    (by rw [e]; norm_num) h
  rw [e, hdOnesOne, add_comm] at s
  rw [s, add_comm]

private theorem hdOnesPow2Sub {n : ℤ} (hn : 0 ≤ n) : ones (pow2 n - 1) = n := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have p : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : pow2 (n : ℤ) - 1 = ((2 ^ n - 1 : ℕ) : ℤ) := by
    rw [hdPow2Nat, Nat.cast_sub p]
    push_cast
    ring
  rw [e, hdOnesNat, hdBitsPow2Sub]

private theorem hdOnesLt {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) (h : m < pow2 n) :
    ones m ≤ n := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [hdPow2Nat] at h
  rw [hdOnesNat]
  exact_mod_cast hdBitsLt n m (by exact_mod_cast h)

private theorem hdPi {t : ℤ} (W : ℤ) (h : 0 ≤ t) : piT t W = ones (W % pow2 t) := by
  unfold piT
  split_ifs with ht
  · obtain rfl : t = 0 := by omega
    have e : pow2 0 = 1 := rfl
    rw [e, Int.emod_one, hdOnesZero]
  · rfl

private theorem hdPiNonneg (t W : ℤ) : 0 ≤ piT t W := by
  unfold piT
  split_ifs
  · exact le_rfl
  · exact hdOnesNonneg _

private theorem hdPiZero (t : ℤ) : piT t 0 = 0 := by
  unfold piT
  split_ifs
  · rfl
  · rw [Int.zero_emod, hdOnesZero]

private theorem hdModMul (a : ℤ) {b : ℤ} (hb : 0 ≤ b) :
    a % (b * 2) = a % b + b * (a / b % 2) := by
  rw [Int.emod_def a (b * 2), Int.emod_def a b, Int.emod_def (a / b) 2,
    Int.ediv_ediv_of_nonneg hb]
  ring

private theorem hdPiSucc {t : ℤ} (W : ℤ) (ht : 0 ≤ t) :
    piT (t + 1) W = piT t W + W / pow2 t % 2 := by
  have p := hdPow2Pos ht
  rw [hdPi W (by omega), hdPi W ht, hdPow2Succ ht, mul_comm 2, hdModMul W p.le,
    hdOnesSplit ht (Int.emod_nonneg _ p.ne') (Int.emod_lt_of_pos _ p) (by omega)]
  have h : W / pow2 t % 2 = 0 ∨ W / pow2 t % 2 = 1 := by omega
  rcases h with h | h <;> rw [h]
  · rw [hdOnesZero]
  · rw [hdOnesOne]

private theorem hdPiMono {a b : ℤ} (W : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) : piT a W ≤ piT b W := by
  induction b, hab using Int.leInduction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [hdPiSucc W (by omega)]
    have := Int.emod_nonneg (W / pow2 b) (show (2 : ℤ) ≠ 0 by norm_num)
    omega

private theorem hdPiBlock {a b : ℤ} (W : ℤ) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → W / pow2 k % 2 = 1) : piT a W + (b - a) ≤ piT b W := by
  induction b, hab using Int.leInduction with
  | base => omega
  | succ b hab ih =>
    have h1 := h b hab (by omega)
    have h2 := ih fun k hk hk' ↦ h k hk (by omega)
    rw [hdPiSucc W (by omega), h1]
    omega

private theorem hdPiShift {a t : ℤ} (x : ℤ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    piT (a + t) (pow2 a * x) = ones (x % pow2 t) := by
  have p := hdPow2Pos ha
  rw [hdPi _ (by omega), hdPow2Add ha ht, Int.mul_emod_mul_of_pos _ _ p,
    hdOnesShift ha (Int.emod_nonneg _ (hdPow2Pos ht).ne')]

private theorem hdOnesAdd {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ones (a + b) ≤ ones a + ones b := by
  have ht : 0 ≤ a + b + 1 := by omega
  have hp := hdLtPow2 ht
  have E : ∀ c, 0 ≤ c → c ≤ a + b → piT (a + b + 1) c = ones c := by
    intro c hc hc'
    rw [hdPi _ ht, Int.emod_eq_of_lt hc (by omega)]
  rw [← E a ha (by omega), ← E b hb (by omega), ← E (a + b) (by omega) le_rfl]
  exact countPiAdd _ _ _

private theorem hdOnesHigh {a D : ℤ} (ha : 0 ≤ a) (hD : 0 ≤ D) : ones (a / pow2 D) ≤ ones a := by
  have p := hdPow2Pos hD
  have s := hdOnesSplit (q := a / pow2 D) hD (Int.emod_nonneg a p.ne')
    (Int.emod_lt_of_pos a p) (Int.ediv_nonneg ha p.le)
  rw [Int.emod_add_mul_ediv] at s
  rw [s]
  have := hdOnesNonneg (a % pow2 D)
  omega

private theorem hdPiLeOnes (t : ℤ) {W : ℤ} (hW : 0 ≤ W) : piT t W ≤ ones W := by
  by_cases ht : 0 ≤ t
  · have p := hdPow2Pos ht
    have s := hdOnesSplit (q := W / pow2 t) ht (Int.emod_nonneg W p.ne')
      (Int.emod_lt_of_pos W p) (Int.ediv_nonneg hW p.le)
    rw [Int.emod_add_mul_ediv] at s
    rw [hdPi W ht, s]
    have := hdOnesNonneg (W / pow2 t)
    omega
  · have e : piT t W = 0 := ite_eq_left (by omega)
    rw [e]
    exact hdOnesNonneg _

private theorem hdTestBit (x : ℤ) (k : ℕ) : x.testBit k = true ↔ x / 2 ^ k % 2 = 1 := by
  cases x with
  | ofNat m =>
    have e : (Int.ofNat m).testBit k = m.testBit k := rfl
    have c : (Int.ofNat m) / 2 ^ k % 2 = ((m / 2 ^ k % 2 : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [e, c, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    omega
  | negSucc m =>
    have e : (Int.negSucc m).testBit k = !m.testBit k := rfl
    have p : (0 : ℤ) < 2 ^ k := by positivity
    have d : (m : ℤ).ediv (2 ^ k) = ((m / 2 ^ k : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [e, Int.negSucc_ediv m p, d, Bool.not_eq_true', Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    omega

private theorem hdZTest (x n : ℤ) : zTestBit x n = true ↔ 0 ≤ n ∧ x / pow2 n % 2 = 1 := by
  unfold zTestBit
  split_ifs with h
  · rw [hdTestBit, hdPow2Of h]
    exact ⟨fun t ↦ ⟨h, t⟩, fun t ↦ t.2⟩
  · exact ⟨fun t ↦ by contradiction, fun t ↦ absurd t.1 h⟩

private theorem hdZsum (f : ℕ → ℤ) (n : ℕ) : zsum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold zsum
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_singleton]

private theorem hdZsumZero (f : ℕ → ℤ) : zsum f 0 = 0 := rfl

private theorem hdZsumSucc (f : ℕ → ℤ) (n : ℕ) : zsum f (n + 1) = zsum f n + f n := by
  rw [hdZsum, hdZsum, Finset.sum_range_succ]

private theorem hdPiZsum (t : ℤ) (f g : ℕ → ℤ) (n : ℕ) (h : ∀ i, i < n → piT t (f i) ≤ g i) :
    piT t (zsum f n) ≤ zsum g n := by
  induction n with
  | zero => rw [hdZsumZero, hdZsumZero, hdPiZero]
  | succ n ih =>
    rw [hdZsumSucc, hdZsumSucc]
    have h1 := countPiAdd t (zsum f n) (f n)
    have h2 := h n (by omega)
    have h3 := ih fun i hi ↦ h i (by omega)
    omega

private theorem hdMzEq (n : ℕ) : Mz n = (rd n).M := rfl

private theorem hdLzEq (n : ℕ) : Lz n = stL (rd n) := rfl

private theorem hdReadingSucc (i : ℕ) : reading (i + 1) = (reading i).bind next := rfl

private theorem hdReadingDef (n : ℕ) : reading n = readingFromFirst (origin + n) := rfl

private theorem hdFromSucc (n : ℕ) :
    readingFromFirst (n + 1) = (readingFromFirst n).bind next := rfl

attribute [local irreducible] next reading readingFromFirst

private theorem hdNoneAdd {i : ℕ} (h : reading i = none) (k : ℕ) : reading (i + k) = none := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, hdReadingSucc, ih, Option.bind_none]

private theorem hdSomeLe {i j : ℕ} (h : reading j ≠ none) (hij : i ≤ j) : reading i ≠ none := by
  intro hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact h (hdNoneAdd hi k)

private theorem hdFromFirst {n : ℕ} (h : readingFromFirst n = none) (k : ℕ) :
    readingFromFirst (n + k) = none := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, hdFromSucc, ih, Option.bind_none]

private theorem hdRd {i : ℕ} (h : reading i ≠ none) : reading i = some (rd i) := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp h
  unfold rd
  rw [hw, Option.getD_some]

private theorem hdNext (i : ℕ) (h : reading (i + 1) ≠ none) :
    next (rd i) = some (rd (i + 1)) := by
  obtain ⟨z, z', e, e', hn⟩ := coordReadingPrev i h
  unfold rd
  rw [e, e', Option.getD_some, Option.getD_some]
  exact hn

private theorem hdParsePos (n : ℕ) :
    ∀ (z : ℤ) (l : List Segment) (u : ℤ), 0 ≤ z → parsePos n z = some (l, u) →
      ∀ s ∈ l, 2 ≤ s.1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z l u hz h s hs
    rw [parsePos] at h
    split_ifs at h with h0 h1 h2 h3
    · exact ih (n / 4) (by omega) (z + 2) l u (by omega) h s hs
    · obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rcases List.mem_cons.mp hs with rfl | hs
      · change 2 ≤ z + 2
        omega
      · exact ih (n / 4) (by omega) 0 r.1 r.2 le_rfl hr s hs
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      obtain rfl := List.mem_singleton.mp hs
      change 2 ≤ z + 2
      omega
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      obtain rfl := List.mem_singleton.mp hs
      change 2 ≤ z + 2
      omega

private theorem hdSegs (z : ReadingStart) : ∀ s ∈ readSegs z, 2 ≤ s.1 := by
  intro s hs
  unfold readSegs at hs
  cases h : parse z.A with
  | none =>
    rw [h] at hs
    exact absurd hs List.not_mem_nil
  | some p =>
    obtain ⟨l, u⟩ := p
    rw [h] at hs
    exact hdParsePos _ 0 l u le_rfl h s hs

private theorem hdSegCons (s : Segment) (t : List Segment) :
    segLen (s :: t) = s.1 + segLen t := by
  unfold segLen
  rw [List.map_cons, List.sum_cons]

private theorem hdSegLen {l : List Segment} (h : ∀ s ∈ l, 2 ≤ s.1) : 0 ≤ segLen l := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih =>
    rw [hdSegCons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun s hs ↦ h s (List.mem_cons_of_mem _ hs)
    omega

private theorem hdRead {z : ReadingStart} {o : ReadResult} (h : read z = some o) :
    o.D = rdD z ∧ 0 ≤ rdQ z ∧ rdD z = z.M + 3 * rdQ z / 2 + 1 := by
  refine ⟨?_, hdSegLen (hdSegs z), rfl⟩
  unfold read at h
  cases hp : parse z.A with
  | none =>
    rw [hp] at h
    exact absurd h.symm (Option.some_ne_none _)
  | some p =>
    obtain ⟨l, u⟩ := p
    rw [hp] at h
    dsimp only at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    have e : readSegs z = l := by
      unfold readSegs
      rw [hp]
    unfold rdD
    rw [e]

private theorem hdRange {z : ReadingStart} (h : startInRange z = true) : 1 ≤ z.p := by
  unfold startInRange at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  by_contra hp
  have h1 := hdPow2Mono (show z.p ≤ 0 by omega)
  have h2 : pow2 0 = 1 := rfl
  omega

private theorem hdOkPos {z : ReadingStart} (h : startOk z = true) :
    1 ≤ z.p ∧ z.M - 2 ≤ z.p ∧ z.p ≤ z.M - 1 ∧ (z.aux = false → z.p = z.M - 1) := by
  unfold startOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨hdRange h1, by omega, by omega, fun ha ↦ ?_⟩
  rw [ha] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h3
  exact h3.1

private theorem hdNu2 (k m : ℕ) (hm : m % 2 = 1) : padicValNat 2 (2 ^ k * m) = k := by
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

private theorem hdK (z : ReadingStart) : 1 ≤ stK z := by
  unfold stK nu2
  have := Int.natCast_nonneg (padicValNat 2 z.A.toNat)
  omega

private theorem hdRetStartK {d v a : ℤ} (hd : 0 ≤ d) (hv : v ≤ pow2 d) (hJ : 1 ≤ retJ a) :
    stK (retStart d v a) = retJ a := by
  have e : (retStart d v a).A = pow2 (retJ a - 1) * (pow2 (d + 1) - 2 * v + 1) := rfl
  have h1 := hdPow2Succ hd
  have h2 : 0 ≤ pow2 (d + 1) - 2 * v + 1 := by omega
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2
  have hodd : m % 2 = 1 := by omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ retJ a - 1 by omega)
  have c : (2 : ℤ) ^ k * (m : ℤ) = ((2 ^ k * m : ℕ) : ℤ) := by
    push_cast
    ring
  unfold stK nu2
  rw [e, hm, hk, hdPow2Nat, c, Int.toNat_natCast, hdNu2 k m hodd]
  omega

private theorem hdRet {d v a : ℤ} {w : ReadingStart} (hd : 0 ≤ d) (h : ret d v a = some w) :
    w.aux = false ∧ w.p = w.M - 1 ∧ (w.h = .S ∨ w.h = .blank) ∧ d + 2 ≤ w.M ∧
      d + 1 ≤ stL w := by
  unfold ret at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  obtain ⟨-, hv, hJ, -, -, -⟩ := c
  have hb : 0 ≤ retBeta a ∧ retBeta a ≤ 1 := by
    unfold retBeta
    omega
  have hK := hdRetStartK hd hv hJ
  have eM : (retStart d v a).M = d + retJ a + 1 + retBeta a := rfl
  refine ⟨rfl, rfl, ?_, by omega, ?_⟩
  · have e : (retStart d v a).h = if retBeta a = 1 then Mark.S else Mark.blank := rfl
    rw [e]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · unfold stL
    omega

private theorem hdOkMain {w : ReadingStart} (hw : startInRange w = true) (ha : w.aux = false)
    (hp : w.p = w.M - 1) (hh : w.h = .S ∨ w.h = .blank) : startOk w = true := by
  have hH : w.h ≠ .H := by
    rcases hh with h | h <;> rw [h] <;> decide
  unfold startOk
  rw [hw, ha]
  simp [hp, hH]

private theorem hdOkAux {w : ReadingStart} (hw : startInRange w = true) (ha : w.aux = true)
    (hp : w.p = w.M - 2 ∨ w.p = w.M - 1) (hh : w.h ≠ .blank) : startOk w = true := by
  unfold startOk
  rw [hw, ha]
  simp [hp, hh]

private theorem hdStep {z z' : ReadingStart} (h : next z = some z') :
    startOk z = true ∧ startOk z' = true ∧ z.M + 1 ≤ rdD z ∧ rdD z ≤ z'.M ∧
      (z'.aux = true →
        z.h = .blank ∧ (z'.h = .S ∨ z'.h = .H) ∧ z'.M ≤ rdD z + 1 ∧ rdD z - 2 ≤ z'.p) ∧
      (z'.aux = false → (z'.h = .S ∨ z'.h = .blank) ∧ rdD z + 1 ≤ stL z') := by
  unfold next at h
  split_ifs at h with hok
  obtain ⟨o, hr, hf⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hn, hw⟩ := Option.filter_eq_some_iff.mp hf
  obtain ⟨hD, hq, hDM⟩ := hdRead hr
  obtain ⟨hp, hp1, hp2, -⟩ := hdOkPos hok
  have hM : z.M + 1 ≤ rdD z := by omega
  refine ⟨hok, ?_⟩
  have Hret : ∀ d v a, rdD z ≤ d → ret d v a = some z' →
      startOk z' = true ∧ z.M + 1 ≤ rdD z ∧ rdD z ≤ z'.M ∧
        (z'.aux = true →
          z.h = .blank ∧ (z'.h = .S ∨ z'.h = .H) ∧ z'.M ≤ rdD z + 1 ∧ rdD z - 2 ≤ z'.p) ∧
        (z'.aux = false → (z'.h = .S ∨ z'.h = .blank) ∧ rdD z + 1 ≤ stL z') := by
    intro d v a hd e
    obtain ⟨ha, hpp, hh, hMw, hLw⟩ := hdRet (by omega) e
    refine ⟨hdOkMain hw ha hpp hh, hM, by omega, fun t ↦ ?_, fun _ ↦ ⟨hh, by omega⟩⟩
    rw [ha] at t
    exact absurd t Bool.false_ne_true
  unfold nextRaw at hn
  dsimp only at hn
  rw [hD] at hn
  cases hh : z.h <;> rw [hh] at hn Hret <;> dsimp only at hn
  · split_ifs at hn with c ev fd
    · obtain ⟨-, -, cf⟩ := c
      obtain rfl := Option.some.inj hn
      refine ⟨hdOkAux hw rfl cf (by simp), hM, le_rfl, fun _ ↦ ?_, fun t ↦ ?_⟩
      · refine ⟨rfl, Or.inl rfl, by change rdD z ≤ rdD z + 1; omega, ?_⟩
        change rdD z - 2 ≤ (Nat.log2 (blankY (rdD z) o.u o.e).toNat : ℤ)
        omega
      · exact absurd t (by simp)
    · obtain rfl := Option.some.inj hn
      refine ⟨hdOkAux hw rfl (Or.inr (by change rdD z = rdD z + 1 - 1; omega)) (by simp), hM,
        by change rdD z ≤ rdD z + 1; omega, fun _ ↦ ?_, fun t ↦ ?_⟩
      · exact ⟨rfl, Or.inr rfl, by change rdD z + 1 ≤ rdD z + 1; omega,
          by change rdD z - 2 ≤ rdD z; omega⟩
      · exact absurd t (by simp)
    · exact Hret _ _ _ (by omega) hn
  · exact Hret _ _ _ le_rfl hn
  · split_ifs at hn
    exact Hret _ _ _ le_rfl hn

private theorem hdReading0 :
    reading 0 ≠ none ∧ (rd 0).aux = false ∧ (rd 0).h = .S ∧ stL (rd 0) = L0 ∧
      stK (rd 0) = K0 := by
  obtain ⟨w, e, h⟩ := initReading0
  have hr : rd 0 = w := by
    unfold rd
    rw [e, Option.getD_some]
  rw [hr, e]
  exact ⟨Option.some_ne_none _, h⟩

private theorem hdOk0 (i : ℕ) (h : reading (i + 1) ≠ none) : startOk (rd i) = true :=
  (hdStep (hdNext i h)).1

private theorem hdOk1 (i : ℕ) (h : reading (i + 1) ≠ none) : startOk (rd (i + 1)) = true :=
  (hdStep (hdNext i h)).2.1

private theorem hdD (i : ℕ) (h : reading (i + 1) ≠ none) :
    Mz i + 1 ≤ rdD (rd i) ∧ rdD (rd i) ≤ Mz (i + 1) := by
  obtain ⟨-, -, h1, h2, -⟩ := hdStep (hdNext i h)
  exact ⟨h1, h2⟩

private theorem hdMle {i j : ℕ} (h : reading j ≠ none) (hij : i ≤ j) : Mz i ≤ Mz j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := hdD j h
    have h2 := ih (hdSomeLe h (by omega))
    omega

private theorem hdDL {i t : ℕ} (h : reading t ≠ none) (hm : isMain t) (hit : i < t) :
    rdD (rd i) + 1 ≤ Lz t := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  obtain ⟨-, -, -, -, -, hf⟩ := hdStep (hdNext j h)
  obtain ⟨-, hL⟩ := hf hm
  change rdD (rd i) + 1 ≤ stL (rd (j + 1))
  rcases eq_or_ne i j with rfl | hne
  · exact hL
  · have hj : reading j ≠ none := hdSomeLe h (by omega)
    have h1 := hdD i (hdSomeLe h (by omega))
    have h2 := hdD j h
    have h3 := hdMle hj (show i + 1 ≤ j by omega)
    omega

private theorem hdMainMark (i : ℕ) (h : reading i ≠ none) (hm : isMain i) :
    (rd i).h = .S ∨ (rd i).h = .blank := by
  cases i with
  | zero => exact Or.inl hdReading0.2.2.1
  | succ j =>
    obtain ⟨-, -, -, -, -, hf⟩ := hdStep (hdNext j h)
    exact (hf hm).1

private theorem hdAux (i : ℕ) (h : reading i ≠ none) (ha : (rd i).aux = true) :
    ∃ k, i = k + 1 ∧ (rd k).h = .blank ∧ isMain k ∧ ((rd i).h = .S ∨ (rd i).h = .H) := by
  cases i with
  | zero => exact absurd (ha.symm.trans hdReading0.2.1) (by simp)
  | succ j =>
    obtain ⟨-, -, -, -, ht, -⟩ := hdStep (hdNext j h)
    obtain ⟨hb, hh, -⟩ := ht ha
    refine ⟨j, rfl, hb, ?_, hh⟩
    change (rd j).aux = false
    by_contra hj
    rw [Bool.not_eq_false] at hj
    cases j with
    | zero => exact absurd (hj.symm.trans hdReading0.2.1) (by simp)
    | succ k =>
      obtain ⟨-, -, -, -, ht', -⟩ := hdStep (hdNext k (hdSomeLe h (by omega)))
      obtain ⟨-, hs, -⟩ := ht' hj
      rcases hs with hs | hs <;> exact absurd (hs.symm.trans hb) (by simp)

private theorem hdLz0Le (t : ℕ) (h : reading t ≠ none) (hm : isMain t) : stL (rd 0) ≤ Lz t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hdLzEq]
  · have h1 := hdDL h hm ht
    have h2 := hdD 0 (hdSomeLe h (show 0 + 1 ≤ t by omega))
    have h3 := hdK (rd 0)
    rw [hdMzEq 0] at h2
    generalize rd 0 = w at h1 h2 h3 ⊢
    unfold stL
    omega

private theorem hdM0 : 10 ^ 31 < Mz 0 := by
  obtain ⟨-, -, -, hL, hK⟩ := hdReading0
  rw [hdMzEq]
  generalize rd 0 = w at hL hK ⊢
  unfold stL L0 at hL
  unfold K0 at hK
  omega

private theorem hdStJ (z : ReadingStart) : 0 ≤ stJ z ∧ stJ z ≤ 2 := by
  unfold stJ
  split_ifs <;> omega

private theorem hdCStep (i : ℕ) (h : reading (i + 1) ≠ none) :
    stR (rd i) = some (rlen i) ∧ 1 ≤ rlen i ∧ cpos (i + 1) = bpos i - stJ (rd (i + 1)) := by
  obtain ⟨hr, hc⟩ := coordCStep i h
  obtain ⟨r, hr', h1, -⟩ := coordRPos _ _ (hdNext i h)
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  exact ⟨hr, h1, hc⟩

private theorem hdCle {i j : ℕ} (h : reading j ≠ none) (hij : i ≤ j) :
    cpos i ≤ cpos j + ((j : ℤ) - i) := by
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ j hij ih =>
    have h1 := ih (hdSomeLe h (by omega))
    obtain ⟨-, h2, h3⟩ := hdCStep j h
    have h4 := hdStJ (rd (j + 1))
    unfold bpos at h3
    omega

private theorem hdCposLow (i : ℕ) (h : reading i ≠ none) : -(i : ℤ) ≤ cpos i := (coordPos i h).2

private theorem hdPosB (i : ℕ) (h : reading i ≠ none) :
    posB i = (stR (rd i)).map (cpos i + ·) := by
  unfold posB
  rw [(coordPos i h).1, hdRd h]

private theorem hdPosBSome {i : ℕ} {b : ℤ} (h : reading i ≠ none) (e : posB i = some b) :
    b = bpos i ∧ stR (rd i) = some (rlen i) := by
  rw [hdPosB i h] at e
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp e
  unfold bpos rlen
  rw [hr, Option.getD_some]
  exact ⟨rfl, rfl⟩

private theorem hdPosBNext (i : ℕ) (h : reading (i + 1) ≠ none) : posB i = some (bpos i) := by
  rw [hdPosB i (hdSomeLe h (by omega)), (hdCStep i h).1]
  rfl

private theorem hdRq {z : ReadingStart} {r : ℤ} (h : stR z = some r) :
    r = if z.aux then rdQ z else rdQ z - stK z + 1 := by
  unfold stR stQ at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hq
  have e : rdQ z = segLen o.1 := by
    unfold rdQ readSegs
    rw [ho]
  rw [e]

private theorem hdLen (i : ℕ) (h : bounded (i + 1)) : rlen i * 10 ^ 12 ≤ Mz i := by
  obtain ⟨z, r, e, er, hl⟩ := h i (by omega)
  have hr : rd i = z := by
    unfold rd
    rw [e, Option.getD_some]
  unfold rlen Mz
  rw [hr, er, Option.getD_some]
  exact hl

private theorem hdBoundedLe {n m : ℕ} (h : bounded n) (hm : m ≤ n) : bounded m :=
  fun i hi ↦ h i (by omega)

private theorem hdReal {n m : ℕ} (h : bounded n) (hm : m ≤ n) : reading m ≠ none :=
  lenReal m (hdBoundedLe h hm)

private theorem hdStops (i : ℕ) (num den L : ℤ) (hd : 0 < den)
    (h : reaches i (num * L / den) → False) : stops i num den L := by
  by_contra hs
  apply h
  intro b e
  have : ¬den * b < num * L := fun hlt ↦ hs ⟨b, e, hlt⟩
  refine Int.ediv_le_of_le_mul hd ?_
  rw [mul_comm b]
  omega

private theorem hdStopsB {i : ℕ} {num den L : ℤ} (h : reading i ≠ none)
    (hs : stops i num den L) : posB i = some (bpos i) ∧ den * bpos i < num * L := by
  obtain ⟨b, e, hb⟩ := hs
  obtain ⟨rfl, -⟩ := hdPosBSome h e
  exact ⟨e, hb⟩

private theorem hdStopsC (i : ℕ) (num den L : ℤ) (hd : 0 < den) (hb : bounded (i + 1))
    (h : stops i num den L) : den * cpos (i + 1) < num * L := by
  have hr : reading (i + 1) ≠ none := hdReal hb le_rfl
  obtain ⟨-, hlt⟩ := hdStopsB (hdSomeLe hr (by omega)) h
  obtain ⟨-, -, hc⟩ := hdCStep i hr
  have hj := hdStJ (rd (i + 1))
  have : den * cpos (i + 1) ≤ den * bpos i := mul_le_mul_of_nonneg_left (by omega) hd.le
  omega

private theorem hdL (t : ℕ) (h : bounded t) (hm : isMain t) :
    10 ^ 31 < Mz t ∧ 239 * Mz t < 1000 * Kz t ∧ 1000 * Kz t < 601 * Mz t ∧
      399 * Mz t < 1000 * Lz t ∧ Lz t = Mz t - Kz t := by
  obtain ⟨h1, h2, h3⟩ := lenKRange t h hm
  exact ⟨lenM t h, h1, h2, h3, rfl⟩

private theorem hdLpos (t : ℕ) (h : bounded t) (hm : isMain t) : 10 ^ 30 < Lz t := by
  have := hdL t h hm
  omega

private theorem hdBnPos (n : ℕ) : 0 < Bn n :=
  mul_pos (by norm_num) (hdPow2Pos (le_max_left _ _))

private theorem hdSmall (t : ℕ) (ht : originPt t) (h : bounded (t + 100)) :
    ((t : ℤ) + 200) * 10 ^ 20 < Lz t := by
  have g := high29 t (t + 100) ht (by omega) (by omega) h
  have e : max 0 (((t + 100 : ℕ) : ℤ) - 100) = t := by omega
  unfold Bn at g
  rw [e] at g
  have p := hdLtPow2 (Int.natCast_nonneg t)
  omega

private theorem hdAbs (x : ℤ) : -|x| ≤ x ∧ x ≤ |x| := ⟨neg_abs_le x, le_abs_self x⟩

private theorem hdFcMono (s : ℤ) (n : ℕ) {x y : ℤ} (h : 0 ≤ s + x) (h' : x ≤ y) :
    Fc s n x ≤ Fc s n y := by
  unfold Fc
  exact hdPiMono _ (by omega) (by omega)

private theorem hdFcBlock (s : ℤ) (n : ℕ) {x y : ℤ} (h : 0 ≤ s + x) (h' : x ≤ y)
    (hb : ∀ k, x ≤ k → k < y → zTestBit (Gv s n) (s + k) = true) :
    Fc s n x + (y - x) ≤ Fc s n y := by
  unfold Fc
  have g := hdPiBlock (a := x + s) (b := y + s) (Gv s n) (by omega) (by omega) (by
    intro k hk hk'
    have t := hb (k - s) (by omega) (by omega)
    rw [add_sub_cancel] at t
    exact ((hdZTest _ _).mp t).2)
  omega

private theorem hdRunStep {s : ℤ} {n : ℕ} {L a b w y c : ℤ} (run : onesBetween s n L a b)
    (h : c * L ≤ 5120000 * Fc s n w) (hw : 0 ≤ s + w)
    (h1 : w ≤ (a * 10000 + 1024) * L / 5120000 + 1)
    (h2 : (a * 10000 + 1024) * L / 5120000 + 1 ≤ y)
    (h3 : 5120000 * y ≤ (b * 10000 - 1024) * L) :
    c * L + 5120000 * y - ((a * 10000 + 1024) * L + 5120000) ≤ 5120000 * Fc s n y := by
  have m := hdFcMono s n hw h1
  have d := Int.emod_add_mul_ediv ((a * 10000 + 1024) * L) 5120000
  have d0 := Int.emod_nonneg ((a * 10000 + 1024) * L) (show (5120000 : ℤ) ≠ 0 by norm_num)
  have d1 := Int.emod_lt_of_pos ((a * 10000 + 1024) * L) (show (0 : ℤ) < 5120000 by norm_num)
  have g := hdFcBlock s n (x := (a * 10000 + 1024) * L / 5120000 + 1) (y := y)
    (by omega) h2 fun k hk hk' ↦ run k (by omega) (by omega)
  omega

private theorem hdRunFull {s : ℤ} {n : ℕ} {L a b w c : ℤ} (run : onesBetween s n L a b)
    (h : c * L ≤ 5120000 * Fc s n w) (hw : 0 ≤ s + w)
    (h1 : w ≤ (a * 10000 + 1024) * L / 5120000 + 1) (hab : a + 1 ≤ b) (hL : 10 ^ 30 < L) :
    (c + (b - a) * 10000 - 2051) * L ≤
      5120000 * Fc s n ((b * 10000 - 1024) * L / 5120000) := by
  have e : (b * 10000 - 1024) * L =
      (a * 10000 + 1024) * L + (b - a) * (10000 * L) - 2048 * L := by ring
  have e' : (c + (b - a) * 10000 - 2051) * L =
      c * L + (b - a) * (10000 * L) - 2051 * L := by ring
  have m : 10000 * L ≤ (b - a) * (10000 * L) :=
    le_mul_of_one_le_left (by omega) (by omega)
  have q := hdRunStep (y := (b * 10000 - 1024) * L / 5120000) run h hw h1 (by omega)
    (by omega)
  omega

private theorem hdFBase (s : ℤ) (n t : ℕ) (ho : originPt t) (hn : t ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) :
    1280000 * Lz t ≤ 5120000 * Fc s n (9999 * Lz t / 10000) ∧ 10 ^ 30 < Lz t ∧
      0 ≤ s + 9999 * Lz t / 10000 := by
  have h := high30 s n t ho hn hb hs
  have hL := hdLpos t (hdBoundedLe hb hn) ho.2.1
  omega

private theorem hdSLe {t z z' : ℕ} (h : SRun t z) (hz : z' ≤ z) : SRun t z' :=
  ⟨h.1, fun k hk ↦ h.2 k (by omega)⟩

private theorem hdSZero {t : ℕ} (h : originPt t) : SRun t 0 := ⟨h, fun _ hk ↦ by omega⟩

theorem headF224 (s : ℤ) (n t : ℕ) :
    SRun t 1 → t + 100 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      148 * Lz t < 100 * Fc s n (224 * Lz t / 100) := by
  intro hS hn hb hs
  obtain ⟨g, hL, hw⟩ := hdFBase s n t hS.1 (by omega) hb hs
  have r1 := highRun1 s n t (hdSLe hS (by omega)) (by omega) hb hs
  rw [show tL 0 = 512 from rfl, show tA 0 = 1152 from rfl] at r1
  generalize Lz t = L at *
  have g1 := hdRunStep (y := 224 * L / 100) r1 g hw (by omega) (by omega) (by omega)
  omega

theorem headF48 (s : ℤ) (n t : ℕ) :
    SRun t 1 → t + 100 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      249 * Lz t < 100 * Fc s n (48 * Lz t / 10) := by
  intro hS hn hb hs
  obtain ⟨g, hL, hw⟩ := hdFBase s n t hS.1 (by omega) hb hs
  have r1 := highRun1 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r2 := highRun2 s n t hS.1 (by omega) hb hs
  rw [show tL 0 = 512 from rfl, show tA 0 = 1152 from rfl] at r1
  rw [show tC 0 = 1920 from rfl, show tL 1 = 2432 from rfl] at r2
  generalize Lz t = L at *
  have g1 := hdRunFull r1 g hw (by omega) (by norm_num) hL
  have g2 := hdRunFull r2 g1 (by omega) (by omega) (by norm_num) hL
  have m := hdFcMono s n (x := (2432 * 10000 - 1024) * L / 5120000) (y := 48 * L / 10)
    (by omega) (by omega)
  omega

theorem headF725 (s : ℤ) (n t : ℕ) :
    SRun t 2 → t + 100 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      499 * Lz t < 100 * Fc s n (725 * Lz t / 100) := by
  intro hS hn hb hs
  obtain ⟨g, hL, hw⟩ := hdFBase s n t hS.1 (by omega) hb hs
  have r1 := highRun1 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r2 := highRun2 s n t hS.1 (by omega) hb hs
  have r3 := highRun3 s n t (hdSLe hS (by omega)) (by omega) hb hs
  rw [show tL 0 = 512 from rfl, show tA 0 = 1152 from rfl] at r1
  rw [show tC 0 = 1920 from rfl, show tL 1 = 2432 from rfl] at r2
  rw [show tL 1 = 2432 from rfl, show tL 2 = 4352 from rfl] at r3
  generalize Lz t = L at *
  have g1 := hdRunFull r1 g hw (by omega) (by norm_num) hL
  have g2 := hdRunFull r2 g1 (by omega) (by omega) (by norm_num) hL
  have g3 := hdRunStep (y := 725 * L / 100) r3 g2 (by omega) (by omega) (by omega) (by omega)
  omega

theorem headF99 (s : ℤ) (n t : ℕ) :
    SRun t 3 → t + 100 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      764 * Lz t < 100 * Fc s n (99 * Lz t / 10) := by
  intro hS hn hb hs
  obtain ⟨g, hL, hw⟩ := hdFBase s n t hS.1 (by omega) hb hs
  have r1 := highRun1 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r2 := highRun2 s n t hS.1 (by omega) hb hs
  have r3 := highRun3 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r4 := highRun4 s n t (hdSLe hS (by omega)) (by omega) hb hs
  rw [show tL 0 = 512 from rfl, show tA 0 = 1152 from rfl] at r1
  rw [show tC 0 = 1920 from rfl, show tL 1 = 2432 from rfl] at r2
  rw [show tL 1 = 2432 from rfl, show tL 2 = 4352 from rfl] at r3
  rw [show tL 2 = 4352 from rfl, show tA 2 = 5472 from rfl] at r4
  generalize Lz t = L at *
  have g1 := hdRunFull r1 g hw (by omega) (by norm_num) hL
  have g2 := hdRunFull r2 g1 (by omega) (by omega) (by norm_num) hL
  have g3 := hdRunFull r3 g2 (by omega) (by omega) (by norm_num) hL
  have g4 := hdRunStep (y := 99 * L / 10) r4 g3 (by omega) (by omega) (by omega) (by omega)
  omega

theorem headF28 (s : ℤ) (n t : ℕ) :
    SRun t 4 → t + 100 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      1142 * Lz t < 100 * Fc s n (28 * Lz t) := by
  intro hS hn hb hs
  obtain ⟨g, hL, hw⟩ := hdFBase s n t hS.1 (by omega) hb hs
  have r1 := highRun1 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r2 := highRun2 s n t hS.1 (by omega) hb hs
  have r3 := highRun3 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r4 := highRun4 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r5 := highRun5 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r6 := highRun6 s n t (hdSLe hS (by omega)) (by omega) hb hs
  rw [show tL 0 = 512 from rfl, show tA 0 = 1152 from rfl] at r1
  rw [show tC 0 = 1920 from rfl, show tL 1 = 2432 from rfl] at r2
  rw [show tL 1 = 2432 from rfl, show tL 2 = 4352 from rfl] at r3
  rw [show tL 2 = 4352 from rfl, show tA 2 = 5472 from rfl] at r4
  rw [show tC 2 = 9120 from rfl, show tA 3 = 9792 from rfl] at r5
  rw [show tL 3 = 13472 from rfl, show tC 3 = 16320 from rfl] at r6
  generalize Lz t = L at *
  have g1 := hdRunFull r1 g hw (by omega) (by norm_num) hL
  have g2 := hdRunFull r2 g1 (by omega) (by omega) (by norm_num) hL
  have g3 := hdRunFull r3 g2 (by omega) (by omega) (by norm_num) hL
  have g4 := hdRunFull r4 g3 (by omega) (by omega) (by norm_num) hL
  have g5 := hdRunFull r5 g4 (by omega) (by omega) (by norm_num) hL
  have g6 := hdRunStep (y := 28 * L) r6 g5 (by omega) (by omega) (by omega) (by omega)
  omega

theorem headF46 (s : ℤ) (n t : ℕ) :
    SRun t 5 → t + 100 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      2942 * Lz t < 100 * Fc s n (46 * Lz t) := by
  intro hS hn hb hs
  obtain ⟨g, hL, hw⟩ := hdFBase s n t hS.1 (by omega) hb hs
  have r1 := highRun1 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r2 := highRun2 s n t hS.1 (by omega) hb hs
  have r3 := highRun3 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r4 := highRun4 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r5 := highRun5 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r6 := highRun6 s n t (hdSLe hS (by omega)) (by omega) hb hs
  have r7 := highRun7 s n t (hdSLe hS (by omega)) (by omega) hb hs
  rw [show tL 0 = 512 from rfl, show tA 0 = 1152 from rfl] at r1
  rw [show tC 0 = 1920 from rfl, show tL 1 = 2432 from rfl] at r2
  rw [show tL 1 = 2432 from rfl, show tL 2 = 4352 from rfl] at r3
  rw [show tL 2 = 4352 from rfl, show tA 2 = 5472 from rfl] at r4
  rw [show tC 2 = 9120 from rfl, show tA 3 = 9792 from rfl] at r5
  rw [show tL 3 = 13472 from rfl, show tC 3 = 16320 from rfl] at r6
  rw [show tC 3 = 16320 from rfl, show tL 4 = 29792 from rfl] at r7
  generalize Lz t = L at *
  have g1 := hdRunFull r1 g hw (by omega) (by norm_num) hL
  have g2 := hdRunFull r2 g1 (by omega) (by omega) (by norm_num) hL
  have g3 := hdRunFull r3 g2 (by omega) (by omega) (by norm_num) hL
  have g4 := hdRunFull r4 g3 (by omega) (by omega) (by norm_num) hL
  have g5 := hdRunFull r5 g4 (by omega) (by omega) (by norm_num) hL
  have g6 := hdRunFull r6 g5 (by omega) (by omega) (by norm_num) hL
  have g7 := hdRunStep (y := 46 * L) r7 g6 (by omega) (by omega) (by omega) (by omega)
  omega

private theorem hdReadF (t i : ℕ) (num den v : ℤ) (ho : originPt t) (hti : t ≤ i)
    (hi : i ≤ t + 106) (hb : bounded i) (hden : 0 < den)
    (hF : ∀ s : ℤ, (i : ℤ) + 2 ≤ s → v * Lz t < 100 * Fc s i (num * Lz t / den))
    (hc : 100 * cpos i ≤ (v - 1) * Lz t) : stops i num den (Lz t) := by
  apply hdStops _ _ _ _ hden
  intro R
  have h24 := count24 ((i : ℤ) + 2) i i _ hb le_rfl le_rfl R
  have hf := hF ((i : ℤ) + 2) le_rfl
  have h29 := high29 t i ho hti hi hb
  have hp := hdBnPos i
  have e : (v - 1) * Lz t = v * Lz t - Lz t := by ring
  omega

theorem headA1 (t : ℕ) :
    SRun t 1 → head33 t → bounded (t + 100) → stops (t + 100) 224 100 (Lz t) := by
  intro hS h33 hb
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  unfold head33 at h33
  exact hdReadF t (t + 100) 224 100 148 hS.1 (by omega) (by omega) hb (by norm_num)
    (fun s hs ↦ headF224 s _ t hS le_rfl hb hs) (by omega)

theorem headA2 (t : ℕ) :
    SRun t 1 → head33 t → bounded (t + 101) → stops (t + 101) 224 100 (Lz t) := by
  intro hS h33 hb
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  apply hdStops _ _ _ _ (by norm_num)
  intro R
  have h25 := count25 (((t + 101 : ℕ) : ℤ) + 2) (t + 101) (t + 100) _ hb le_rfl le_rfl R
  have hF := headF224 (((t + 101 : ℕ) : ℤ) + 2) (t + 101) t hS (by omega) hb le_rfl
  have h29 := high29 t (t + 101) hS.1 (by omega) (by omega) hb
  unfold head33 at h33
  omega

theorem headA3 (t : ℕ) :
    SRun t 1 → head33 t → bounded (t + 102) → stops (t + 102) 48 10 (Lz t) := by
  intro hS h33 hb
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  have hc : 100 * cpos (t + 102) < 224 * Lz t :=
    hdStopsC (t + 101) 224 100 _ (by norm_num) hb
      (headA2 t hS h33 (hdBoundedLe hb (by omega)))
  exact hdReadF t (t + 102) 48 10 249 hS.1 (by omega) (by omega) hb (by norm_num)
    (fun s hs ↦ headF48 s _ t hS (by omega) hb hs) (by omega)

theorem headA4 (t : ℕ) :
    SRun t 2 → head33 t → bounded (t + 103) → stops (t + 103) 725 100 (Lz t) := by
  intro hS h33 hb
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  have hc : 10 * cpos (t + 103) < 48 * Lz t :=
    hdStopsC (t + 102) 48 10 _ (by norm_num) hb
      (headA3 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
  exact hdReadF t (t + 103) 725 100 499 hS.1 (by omega) (by omega) hb (by norm_num)
    (fun s hs ↦ headF725 s _ t hS (by omega) hb hs) (by omega)

theorem headA5 (t : ℕ) :
    SRun t 3 → head33 t → bounded (t + 104) → stops (t + 104) 99 10 (Lz t) := by
  intro hS h33 hb
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  have hc : 100 * cpos (t + 104) < 725 * Lz t :=
    hdStopsC (t + 103) 725 100 _ (by norm_num) hb
      (headA4 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
  exact hdReadF t (t + 104) 99 10 764 hS.1 (by omega) (by omega) hb (by norm_num)
    (fun s hs ↦ headF99 s _ t hS (by omega) hb hs) (by omega)

theorem headA6 (t : ℕ) :
    SRun t 4 → head33 t → bounded (t + 105) → stops (t + 105) 28 1 (Lz t) := by
  intro hS h33 hb
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  have hc : 10 * cpos (t + 105) < 99 * Lz t :=
    hdStopsC (t + 104) 99 10 _ (by norm_num) hb
      (headA5 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
  refine hdReadF t (t + 105) 28 1 1142 hS.1 (by omega) (by omega) hb (by norm_num)
    (fun s hs ↦ ?_) (by omega)
  rw [Int.ediv_one]
  exact headF28 s _ t hS (by omega) hb hs

theorem headA7 (t : ℕ) :
    SRun t 5 → head33 t → bounded (t + 106) → stops (t + 106) 46 1 (Lz t) := by
  intro hS h33 hb
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  have hc : 1 * cpos (t + 106) < 28 * Lz t :=
    hdStopsC (t + 105) 28 1 _ (by norm_num) hb
      (headA6 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
  refine hdReadF t (t + 106) 46 1 2942 hS.1 (by omega) (by omega) hb (by norm_num)
    (fun s hs ↦ ?_) (by omega)
  rw [Int.ediv_one]
  exact headF46 s _ t hS (by omega) hb hs

private def hdB : ℕ → ℤ
  | 2 => 224
  | 3 => 480
  | 4 => 725
  | 5 => 990
  | 6 => 2800
  | _ => 4600

private theorem hdC (t m j : ℕ) (hS : SRun t m) (h1 : 1 ≤ m) (h5 : m ≤ 5)
    (hj : j = m + 1 ∨ j = m + 2) (h33 : head33 t) (hb : bounded (t + 100 + j)) :
    100 * cpos (t + 100 + j) ≤ hdB j * Lz t := by
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  have h : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · have c : 100 * cpos (t + 102) < 224 * Lz t :=
      hdStopsC (t + 101) 224 100 _ (by norm_num) hb
        (headA2 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
    change 100 * cpos (t + 102) ≤ 224 * Lz t
    omega
  · have c : 10 * cpos (t + 103) < 48 * Lz t :=
      hdStopsC (t + 102) 48 10 _ (by norm_num) hb
        (headA3 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
    change 100 * cpos (t + 103) ≤ 480 * Lz t
    omega
  · have c : 100 * cpos (t + 104) < 725 * Lz t :=
      hdStopsC (t + 103) 725 100 _ (by norm_num) hb
        (headA4 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
    change 100 * cpos (t + 104) ≤ 725 * Lz t
    omega
  · have c : 10 * cpos (t + 105) < 99 * Lz t :=
      hdStopsC (t + 104) 99 10 _ (by norm_num) hb
        (headA5 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
    change 100 * cpos (t + 105) ≤ 990 * Lz t
    omega
  · have c : 1 * cpos (t + 106) < 28 * Lz t :=
      hdStopsC (t + 105) 28 1 _ (by norm_num) hb
        (headA6 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
    change 100 * cpos (t + 106) ≤ 2800 * Lz t
    omega
  · have c : 1 * cpos (t + 107) < 46 * Lz t :=
      hdStopsC (t + 106) 46 1 _ (by norm_num) hb
        (headA7 t (hdSLe hS (by omega)) h33 (hdBoundedLe hb (by omega)))
    change 100 * cpos (t + 107) ≤ 4600 * Lz t
    omega

theorem head71Short (t m i' : ℕ) :
    SRun t m → 1 ≤ m → m ≤ 5 → (rd (t + m)).h = .blank → nextMain (t + m) i' →
      head33 t → bounded (i' + 100) → head33 i' := by
  intro hS h1 h5 _ hn h33 hb
  have hL' := high27Next t m i' hS h5 hn (hdBoundedLe hb (by omega))
  have hi : i' = t + m + 1 ∨ i' = t + m + 2 := by
    rcases hn.2.2.2 with e | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  obtain ⟨j, rfl⟩ : ∃ j, i' = t + j := ⟨i' - t, by omega⟩
  have hj : j = m + 1 ∨ j = m + 2 := by omega
  have e : t + j + 100 = t + 100 + j := by omega
  rw [e] at hb
  have c := hdC t m j hS h1 h5 hj h33 hb
  have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
  unfold head33
  rw [e]
  have hL2 := hdAbs (512 * Lz (t + j) - tL (m + 1) * Lz t)
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · rw [show tL (1 + 1) = 4352 from rfl] at hL' hL2
    rcases hj with rfl | rfl
    · change _ ≤ 224 * Lz t at c
      omega
    · change _ ≤ 480 * Lz t at c
      omega
  · rw [show tL (2 + 1) = 13472 from rfl] at hL' hL2
    rcases hj with rfl | rfl
    · change _ ≤ 480 * Lz t at c
      omega
    · change _ ≤ 725 * Lz t at c
      omega
  · rw [show tL (3 + 1) = 29792 from rfl] at hL' hL2
    rcases hj with rfl | rfl
    · change _ ≤ 725 * Lz t at c
      omega
    · change _ ≤ 990 * Lz t at c
      omega
  · rw [show tL (4 + 1) = 80312 from rfl] at hL' hL2
    rcases hj with rfl | rfl
    · change _ ≤ 990 * Lz t at c
      omega
    · change _ ≤ 2800 * Lz t at c
      omega
  · rw [show tL (5 + 1) = 192032 from rfl] at hL' hL2
    rcases hj with rfl | rfl
    · change _ ≤ 2800 * Lz t at c
      omega
    · change _ ≤ 4600 * Lz t at c
      omega

private theorem hdSNext (t z : ℕ) (hS : SRun t (z + 1)) (hb : bounded (t + z + 2)) :
    nextMain (t + z) (t + z + 1) := by
  obtain ⟨-, hm, hs⟩ := hS.2 z (by omega)
  obtain ⟨i', hn⟩ := lenNextMain (t + z) hb hm
  have hle : i' ≤ t + z + 2 := by
    rcases hn.2.2.2 with e | ⟨e, -⟩ <;> omega
  obtain ⟨e, -⟩ := highNextS _ _ (hdBoundedLe hb hle) hn hs
  exact e ▸ hn

private theorem hdLongRead (t z : ℕ) (hS : SRun t z) (hz : 6 ≤ z) (hb : bounded (t + z + 100))
    (hc : 100 * cpos (t + z + 100) < 43 * Lz (t + z)) :
    stops (t + z + 100) 9999 10000 (Lz (t + z)) := by
  apply hdStops _ _ _ _ (by norm_num)
  intro R
  have h24 := count24 (((t + z + 100 : ℕ) : ℤ) + 2) _ _ _ hb le_rfl le_rfl R
  have hF := high31 (((t + z + 100 : ℕ) : ℤ) + 2) (t + z + 100) t z hS hz (by omega) hb le_rfl
  have h29 := high29Long t z (t + z + 100) hS hz (by omega) (by omega) hb
  have hp := hdBnPos (t + z + 100)
  omega

theorem head71LongC (t z : ℕ) :
    SRun t z → 6 ≤ z → head33 t → bounded (t + z + 100) →
      100 * cpos (t + z + 100) < 43 * Lz (t + z) := by
  intro hS hz h33
  induction z, hz using Nat.le_induction with
  | base =>
    intro hb
    have hS4 : SRun t 4 := hdSLe hS (by omega)
    have hS5 : SRun t 5 := hdSLe hS (by omega)
    have hn : nextMain (t + 5) (t + 5 + 1) := hdSNext t 5 hS (hdBoundedLe hb (by omega))
    have hL' := high27Next t 5 _ hS5 le_rfl hn (hdBoundedLe hb (by omega))
    have c : 1 * cpos (t + 106) < 28 * Lz t :=
      hdStopsC (t + 105) 28 1 _ (by norm_num) (hdBoundedLe hb (by omega))
        (headA6 t hS4 h33 (hdBoundedLe hb (by omega)))
    have hL := hdLpos t (hdBoundedLe hb (by omega)) hS.1.2.1
    rw [show tL (5 + 1) = 192032 from rfl] at hL'
    have hL2 := hdAbs (512 * Lz (t + 5 + 1) - 192032 * Lz t)
    change 1 * cpos (t + 6 + 100) < 28 * Lz t at c
    change 100 * cpos (t + 6 + 100) < 43 * Lz (t + 6)
    change |512 * Lz (t + 6) - 192032 * Lz t| * 10000 < 512 * Lz t at hL'
    change -|512 * Lz (t + 6) - 192032 * Lz t| ≤ 512 * Lz (t + 6) - 192032 * Lz t ∧ _ at hL2
    omega
  | succ z hz ih =>
    intro hb
    have hSz : SRun t z := hdSLe hS (by omega)
    have hbz : bounded (t + z + 100) := hdBoundedLe hb (by omega)
    have R := hdLongRead t z hSz hz hbz (ih hSz hbz)
    have c : 10000 * cpos (t + z + 100 + 1) < 9999 * Lz (t + z) :=
      hdStopsC (t + z + 100) 9999 10000 _ (by norm_num) (hdBoundedLe hb (by omega)) R
    have hn : nextMain (t + z) (t + z + 1) := hdSNext t z hS (hdBoundedLe hb (by omega))
    have hL' := (high28Next t z _ hSz hz hn (hdBoundedLe hb (by omega))).1
    have hm := (hS.2 z (by omega)).2.1
    have hL := hdLpos (t + z) (hdBoundedLe hb (by omega)) hm
    change 10000 * cpos (t + (z + 1) + 100) < 9999 * Lz (t + z) at c
    change 2374 * Lz (t + z) < 1000 * Lz (t + (z + 1)) at hL'
    omega

theorem head71LongRead (t z : ℕ) :
    SRun t z → 6 ≤ z → head33 t → bounded (t + z + 100) →
      stops (t + z + 100) 1 1 (Lz (t + z)) := by
  intro hS hz h33 hb
  have c := head71LongC t z hS hz h33 hb
  obtain ⟨b, e, hlt⟩ := hdLongRead t z hS hz hb c
  have hm := (highSRun t z hS (hdBoundedLe hb (by omega))).2.1
  have hL := hdLpos (t + z) (hdBoundedLe hb (by omega)) hm
  exact ⟨b, e, by omega⟩

theorem head71LongF (s : ℤ) (n t z : ℕ) :
    SRun t z → 6 ≤ z → (rd (t + z)).h = .blank →
      t + z + 100 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      Lz (t + z) < Fc s n (78 * (2 * Lz (t + z) + 5 * Kz (t + z)) / 200) := by
  intro hS hz hblank hn hb hs
  have hF := high31 s n t z hS hz (by omega) hb hs
  have hbz : bounded (t + z) := hdBoundedLe hb (by omega)
  obtain ⟨k1, k2, -⟩ := high28 t z hS hz hbz
  have hm := (highSRun t z hS hbz).2.1
  have hL := hdLpos (t + z) hbz hm
  have run := highRunLongBlank s n t z
  generalize hLe : Lz (t + z) = L at *
  generalize Kz (t + z) = K at *
  have mono := hdFcMono s n (x := 9999 * L / 10000) (y := (25000 * K + 2 * L) / 10000 + 1)
    (by omega) (by omega)
  have block := hdFcBlock s n (x := (25000 * K + 2 * L) / 10000 + 1)
    (y := 78 * (2 * L + 5 * K) / 200) (by omega) (by omega) fun k hk hk' ↦
      run k hS hz hblank (by omega) hb hs (by omega) (by omega)
  omega

theorem head71LongSecond (t z : ℕ) :
    SRun t z → 6 ≤ z → (rd (t + z)).h = .blank → head33 t → bounded (t + z + 101) →
      stops (t + z + 101) 78 200 (2 * Lz (t + z) + 5 * Kz (t + z)) := by
  intro hS hz hblank h33 hb
  have hb0 : bounded (t + z + 100) := hdBoundedLe hb (by omega)
  have c := head71LongC t z hS hz h33 hb0
  have R0 := hdLongRead t z hS hz hb0 c
  have c1 : 10000 * cpos (t + z + 101) < 9999 * Lz (t + z) :=
    hdStopsC (t + z + 100) 9999 10000 _ (by norm_num) hb R0
  apply hdStops _ _ _ _ (by norm_num)
  intro R
  have h24 := count24 (((t + z + 101 : ℕ) : ℤ) + 2) _ _ _ hb le_rfl le_rfl R
  have hF := head71LongF (((t + z + 101 : ℕ) : ℤ) + 2) (t + z + 101) t z hS hz hblank
    (by omega) hb le_rfl
  have h29 := high29Long t z (t + z + 101) hS hz (by omega) (by omega) hb
  have hp := hdBnPos (t + z + 101)
  omega

theorem head71LongNext (t z i' : ℕ) :
    SRun t z → 6 ≤ z → (rd (t + z)).h = .blank → nextMain (t + z) i' →
      head33 t → bounded (i' + 100) → head33 i' := by
  intro hS hz hblank hn h33 hb
  have hi : i' = t + z + 1 ∨ i' = t + z + 2 := by
    rcases hn.2.2.2 with e | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hbi : bounded i' := hdBoundedLe hb (by omega)
  have hL' := high28Next t z i' hS hz hn hbi
  have h18 := len18 _ _ hbi hn
  dsimp only at h18
  rw [hblank] at h18
  dsimp only at h18
  have h18' := hdAbs (2 * Lz i' - (2 * Lz (t + z) + 5 * Kz (t + z)))
  have h181 := h18.1
  have hbz : bounded (t + z) := hdBoundedLe hbi (by omega)
  have hm := (highSRun t z hS hbz).2.1
  have M := hdL (t + z) hbz hm
  unfold head33
  rcases hi with rfl | rfl
  · have hb0 : bounded (t + z + 100) := hdBoundedLe hb (by omega)
    have c := head71LongC t z hS hz h33 hb0
    have R0 := hdLongRead t z hS hz hb0 c
    have c1 : 10000 * cpos (t + z + 100 + 1) < 9999 * Lz (t + z) :=
      hdStopsC (t + z + 100) 9999 10000 _ (by norm_num) (hdBoundedLe hb (by omega)) R0
    change 10000 * cpos (t + z + 1 + 100) < 9999 * Lz (t + z) at c1
    omega
  · have hb1 : bounded (t + z + 101) := hdBoundedLe hb (by omega)
    have R1 := head71LongSecond t z hS hz hblank h33 hb1
    have c1 : 200 * cpos (t + z + 101 + 1) < 78 * (2 * Lz (t + z) + 5 * Kz (t + z)) :=
      hdStopsC (t + z + 101) 78 200 _ (by norm_num) (hdBoundedLe hb (by omega)) R1
    change 200 * cpos (t + z + 2 + 100) < 78 * (2 * Lz (t + z) + 5 * Kz (t + z)) at c1
    omega

theorem head72Old (t l : ℕ) :
    originPt t → (rd t).h = .blank → head33 t → bounded (t + 100) → l < t + 100 →
      100000 * bpos l ≤ 100000 * cpos (t + 100) + Lz t ∧ -Lz t ≤ 100000 * cpos l := by
  intro ho _ _ hb hl
  have hsm := hdSmall t ho hb
  have hr : reading (t + 100) ≠ none := lenReal _ hb
  have hrS : reading (l + 1) ≠ none := hdSomeLe hr (by omega)
  have hrl : reading l ≠ none := hdSomeLe hr (by omega)
  have c := hdCle hr (show l + 1 ≤ t + 100 by omega)
  obtain ⟨-, -, e⟩ := hdCStep l hrS
  have h1 := hdCposLow l hrl
  have h2 := hdStJ (rd (l + 1))
  omega

theorem head72Start (t l : ℕ) :
    originPt t → (rd t).h = .blank → head33 t → bounded (t + 100) → l < t + 100 →
      60 * Lz t ≤ 100 * bpos l → 48 * Lz t < 1000 * cpos l := by
  intro ho hblank _ hb hl h60
  have ht : t ≠ 0 := by
    intro h
    rw [h] at hblank
    exact absurd (hblank.symm.trans hdReading0.2.2.1) (by simp)
  have hr : reading (t + 100) ≠ none := lenReal _ hb
  have hrS : reading (l + 1) ≠ none := hdSomeLe hr (by omega)
  have hF := high32 (((t + 100 : ℕ) : ℤ) + 2) (t + 100) t ho ht (by omega) hb le_rfl
  have R : reaches l (6 * Lz t / 10) := by
    intro b e
    rw [hdPosBNext l hrS] at e
    obtain rfl := Option.some.inj e
    omega
  have h24 := count24 (((t + 100 : ℕ) : ℤ) + 2) (t + 100) l _ hb (by omega) le_rfl R
  have h29 := high29 t (t + 100) ho (by omega) (by omega) hb
  have hp := hdBnPos (t + 100)
  omega

private theorem hdPosTerms (sg s : Bool) (e : ℤ) (p : ℕ) :
    ∀ k : ℤ, (s, e) ∈ posTerms sg p k → k ≤ e ∧ pow2 (e - k) ≤ p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro k h
    rw [posTerms] at h
    split_ifs at h with h0 h2
    · exact absurd h List.not_mem_nil
    · obtain ⟨h1, h3⟩ := ih (p / 2) (by omega) (k + 1) h
      have q := hdPow2Succ (show 0 ≤ e - (k + 1) by omega)
      rw [show e - (k + 1) + 1 = e - k by ring] at q
      exact ⟨by omega, by omega⟩
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h
        have q : pow2 0 = 1 := rfl
        rw [sub_self, q]
        exact ⟨le_rfl, by omega⟩
      · obtain ⟨h1, h3⟩ := ih (p / 2) (by omega) (k + 1) h
        have q := hdPow2Succ (show 0 ≤ e - (k + 1) by omega)
        rw [show e - (k + 1) + 1 = e - k by ring] at q
        exact ⟨by omega, by omega⟩

private theorem hdBinTerms {sg s : Bool} {e m N : ℤ} (h : (s, e) ∈ binTerms sg m)
    (hm : |m| < pow2 N) : 0 ≤ e ∧ e < N := by
  obtain ⟨h1, h2⟩ := hdPosTerms sg s e _ 0 h
  rw [sub_zero] at h2
  rw [Int.abs_eq_natAbs] at hm
  refine ⟨h1, ?_⟩
  by_contra hc
  have := hdPow2Mono (show N ≤ e by omega)
  omega

private theorem hdInShift {sg : Bool} {e k : ℤ} {l : List Term} (h : (sg, e) ∈ shiftTerms k l) :
    ∃ e0, e = e0 + k ∧ (sg, e0) ∈ l := by
  unfold shiftTerms at h
  obtain ⟨⟨b, x⟩, hin, he⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨x, rfl, hin⟩

private theorem hdLow (s : ℤ) (l : ℕ) (sg : Bool) (e : ℤ) (h : reading (l + 1) ≠ none)
    (hs : (l : ℤ) + 2 ≤ s) (hin : (sg, e) ∈ lowTerms s l) :
    e < s + bpos l ∨ e ≤ s + cpos (l + 1) + 2 := by
  have hl : reading l ≠ none := hdSomeLe h (by omega)
  have h1 := hdCposLow l hl
  obtain ⟨-, hr, -⟩ := hdCStep l h
  have hN : 0 ≤ s + bpos l := by
    unfold bpos
    omega
  unfold lowTerms at hin
  rcases List.mem_append.mp hin with hin | hin
  · left
    have p := hdPow2Pos hN
    have m1 := Int.emod_nonneg (Zs s l) p.ne'
    have m2 := Int.emod_lt_of_pos (Zs s l) p
    exact (hdBinTerms hin (by rw [abs_of_nonneg m1]; exact m2)).2
  · right
    obtain ⟨e0, rfl, hin0⟩ := hdInShift hin
    have hd := coord12 _ _ (hdNext l h)
    change -pow2 (stJ (rd (l + 1))) ≤ dlt l ∧ dlt l < pow2 (stJ (rd (l + 1))) at hd
    have hj := hdStJ (rd (l + 1))
    have p := hdPow2Mono (show stJ (rd (l + 1)) ≤ 2 by omega)
    have e2 : pow2 2 = 4 := rfl
    have e3 : pow2 3 = 8 := rfl
    have := hdBinTerms (N := 3) hin0 (by rw [abs_lt]; omega)
    omega

private theorem hdVTerms (base : ℤ) (sg : Bool) (e : ℤ) (l : List Segment) :
    ∀ c, (sg, e) ∈ vTerms base c l →
      ∃ pre g post, l = pre ++ g :: post ∧
        ((sg = true ∧ (e = base + 3 * segLen (g :: post) / 2 ∨
              e = base + 3 * segLen (g :: post) / 2 + 1)) ∨
          (sg = false ∧ e = base + 3 * segLen (g :: post) / 2 + segK g + 2)) := by
  induction l with
  | nil =>
    intro c h
    rw [vTerms] at h
    exact absurd h List.not_mem_nil
  | cons g t ih =>
    intro c h
    rw [vTerms] at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨[], g, t, rfl, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨[], g, t, rfl, Or.inl ?_⟩
        split_ifs at h
        · rcases List.mem_cons.mp h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact ⟨rfl, Or.inl rfl⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
            exact ⟨rfl, Or.inr rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
          exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨pre, g', post, he, hg⟩ := ih 1 h
      exact ⟨g :: pre, g', post, by rw [he, List.cons_append], hg⟩

private theorem hdSegIn (pre : List Segment) (g : Segment) (post : List Segment)
    (h : ∀ s ∈ pre ++ g :: post, 2 ≤ s.1) : 2 ≤ g.1 ∧ g.1 ≤ segLen (g :: post) := by
  have h1 := h g (List.mem_append_right _ List.mem_cons_self)
  have h2 := hdSegLen (l := post) fun s hs ↦
    h s (List.mem_append_right _ (List.mem_cons_of_mem _ hs))
  rw [hdSegCons]
  omega

private theorem hdSegK (g : Segment) : g.1 - 1 ≤ segK g ∧ segK g ≤ g.1 := by
  unfold segK
  obtain ⟨d, q⟩ := g
  cases q <;> dsimp only <;> omega

private theorem hdVterm (s : ℤ) (l : ℕ) (sg : Bool) (e : ℤ) (h : reading (l + 1) ≠ none)
    (hin : (sg, e) ∈ vtermsAt s l) :
    ∃ (V : ℤ) (g : Segment),
      2 ≤ V ∧ V % 2 = 0 ∧ V ≤ rlen l ∧ (0 ≤ segK g ∧ segK g ≤ V) ∧
        ((rd l).aux = false → zTestBit (stX (rd l)) (rlen l - V - 2) = true) ∧
        ((rd l).aux = true → V < rlen l → zTestBit (stX (rd l)) (rlen l - V - 2) = true) ∧
        ((sg = true ∧ (e = s + bpos l - 1 + 3 * V / 2 ∨ e = s + bpos l - 1 + 3 * V / 2 + 1)) ∨
          (sg = false ∧ e = s + bpos l - 1 + 3 * V / 2 + segK g + 2)) := by
  unfold vtermsAt at hin
  obtain ⟨pre, g, post, he, hg⟩ := hdVTerms _ _ _ _ _ hin
  have he' : ∃ pre', readSegs (rd l) = pre' ++ g :: post ∧ ((rd l).aux = false → pre' ≠ []) := by
    unfold vsegs at he
    cases ha : (rd l).aux
    · rw [ha] at he
      simp only [Bool.false_eq_true, ↓reduceIte] at he
      cases hr : readSegs (rd l) with
      | nil =>
        rw [hr, List.tail_nil] at he
        exact absurd (congrArg List.length he) (by simp)
      | cons a t =>
        rw [hr, List.tail_cons] at he
        exact ⟨a :: pre, by rw [he, List.cons_append], fun _ ↦ List.cons_ne_nil _ _⟩
    · rw [ha] at he
      simp only [↓reduceIte] at he
      exact ⟨pre, he, fun h ↦ absurd h (by simp)⟩
  obtain ⟨pre', he', hne⟩ := he'
  obtain ⟨hr, -⟩ := hdCStep l h
  have c14 := coord14 _ _ pre' g post (rlen l) (hdNext l h) hr he' hne
  dsimp only at c14
  obtain ⟨h1, h2, h3, h4, h5⟩ := c14
  have F := hdSegs (rd l)
  rw [he'] at F
  have F' := hdSegIn _ _ _ F
  have k := hdSegK g
  refine ⟨segLen (g :: post), g, h1, h2, by omega, ⟨by omega, by omega⟩,
    fun ha ↦ h5 (hne ha), fun _ hlt ↦ h5 fun ep ↦ ?_, hg⟩
  have := (h4 ep).2
  omega

private theorem hdWCases {s : ℤ} {n i : ℕ} {l0 : List Term} {sg : Bool} {e : ℤ}
    (h : (sg, e) ∈ WTerms s n i l0) :
    (sg, e) ∈ GTerms s n l0 ∨
      ∃ l, l < i ∧ ((sg, e) ∈ lowTerms s l ∨ (sg, e) ∈ vtermsAt s l) := by
  unfold WTerms at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
    exact Or.inr ⟨l, List.mem_range.mp hl, List.mem_append.mp h⟩

private theorem hdWHead {s : ℤ} {n i : ℕ} {l0 : List Term} {t : ℕ} {sg : Bool} {e : ℤ}
    (ht : t < n) (h : (sg, e) ∈ headTerms s t) : (sg, e) ∈ WTerms s n i l0 := by
  unfold WTerms GTerms
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, ?_⟩
  unfold highTerms
  exact List.mem_append_right _ h

private theorem hdX0 : ∃ l0, x0Rep l0 := by
  obtain ⟨l, hl⟩ := initX0Terms (rd 0) (hdRd hdReading0.1)
  exact ⟨l, hl⟩

private theorem hdFew (i : ℕ) (d : ℤ) (hb : bounded i) (hi : 1 ≤ i) (hd : 0 ≤ d)
    (hr : ∀ r, stR (rd i) = some r → d ≤ r) :
    ones (xz i % pow2 d) ≤ 1020 * pow2 (max 0 ((i : ℤ) - 100)) - 18 := by
  have hok : startOk (rd i) = true := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hdOk1 j (lenReal _ hb)
  have hp := hdPow2Pos (le_max_left 0 ((i : ℤ) - 100))
  have ho := countOmegaX i hb
  unfold xz at ho ⊢
  cases er : stR (rd i) with
  | some r =>
    have hr' := hr r er
    have h1 := (count51Read _ _ _ hok er ho).1
    have g := hdPiMono (stX (rd i)) hd hr'
    rw [hdPi _ hd, hdPi _ (by omega)] at g
    omega
  | none =>
    have := count51Prefix _ _ d hok er ho hd
    omega

private theorem hdIso (s : ℤ) (i : ℕ) (l0 : List Term) (v h : ℤ) (hb : bounded i)
    (hi : 100 ≤ i) (hs : (i : ℤ) + 2 ≤ s) (hx : x0Rep l0)
    (hin : (false, v) ∈ WTerms s i i l0)
    (hiso : ∀ e, (true, e) ∈ WTerms s i i l0 → e < v - h ∨ v + h < e)
    (hh : 10 * Bn i < h) (hlo : s + cpos i ≤ v + h) (hr : reaches i (v + h - s)) : False := by
  obtain ⟨hok, hsum⟩ := countWSum s i i l0 hb le_rfl hs hx
  have hlen := countWLength s i i l0 hb le_rfl hs hx
  have hc := countNegIsolated _ (Bn i) v h hlen.le hok hin hiso hh
  have eW : Wv s i i = pow2 (s + cpos i) * xz i := by
    unfold Wv Zs xz
    ring
  rw [hsum, eW] at hc
  have hv := hdPiNonneg v (pow2 (s + cpos i) * xz i)
  have hrd : reading i ≠ none := lenReal _ hb
  have hc0 := hdCposLow i hrd
  have hd : 0 ≤ v + h - (s + cpos i) := by omega
  have eS := hdPiShift (a := s + cpos i) (t := v + h - (s + cpos i)) (xz i) (by omega) hd
  rw [add_sub_cancel] at eS
  rw [eS] at hc
  have hfew := hdFew i (v + h - (s + cpos i)) hb (by omega) hd fun r er ↦ by
    have e : posB i = some (cpos i + r) := by
      rw [hdPosB i hrd, er]
      rfl
    have := hr _ e
    omega
  have hp := hdPow2Pos (le_max_left 0 ((i : ℤ) - 100))
  unfold Bn at hh hc
  omega

private theorem hdReachesLe {i : ℕ} {t t' : ℤ} (h : reaches i t) (h' : t' ≤ t) :
    reaches i t' := fun b e ↦ h'.trans (h b e)

theorem head14Terms (s : ℤ) (l : ℕ) (e : ℤ) :
    reading (l + 1) ≠ none → (l : ℤ) + 2 ≤ s →
      ((true, e) ∈ vtermsAt s l → 2 * (e - s) ≤ 5 * bpos l - 3 * cpos l) ∧
        ((false, e) ∈ vtermsAt s l → 2 * (e - s) ≤ 7 * bpos l - 5 * cpos l + 2) := by
  intro h _
  obtain ⟨-, hr, -⟩ := hdCStep l h
  constructor
  · intro hin
    obtain ⟨V, g, h2, hev, hV, hk, -, -, hg⟩ := hdVterm s l _ e h hin
    rcases hg with ⟨-, hg⟩ | ⟨hs, -⟩
    · unfold bpos at hg ⊢
      omega
    · exact absurd hs (by simp)
  · intro hin
    obtain ⟨V, g, h2, hev, hV, hk, -, -, hg⟩ := hdVterm s l _ e h hin
    rcases hg with ⟨hs, -⟩ | ⟨-, hg⟩
    · exact absurd hs (by simp)
    · unfold bpos at hg ⊢
      omega

theorem head35 (s : ℤ) (t l : ℕ) (sg : Bool) (e : ℤ) :
    originPt t → (rd t).h = .blank → head33 t →
      bounded (t + 100) → l < t + 100 → (t : ℤ) + 103 ≤ s →
      ((true, e) ∈ vtermsAt s l → 100 * (e - s) < 145 * Lz t + 60 * cpos (t + 100)) ∧
        ((false, e) ∈ vtermsAt s l → 100 * (e - s) < 277 * Lz t) ∧
        ((sg, e) ∈ lowTerms s l → 100 * (e - s) < 80 * Lz t) := by
  intro ho hblank h33 hb hl hs
  have hr : reading (t + 100) ≠ none := lenReal _ hb
  have hrS : reading (l + 1) ≠ none := hdSomeLe hr (by omega)
  have hsm := hdSmall t ho hb
  obtain ⟨ht, hf⟩ := head14Terms s l e hrS (by omega)
  obtain ⟨b1, c1⟩ := head72Old t l ho hblank h33 hb hl
  have hst := head72Start t l ho hblank h33 hb hl
  unfold head33 at h33
  refine ⟨fun hin ↦ ?_, fun hin ↦ ?_, fun hin ↦ ?_⟩
  · have := ht hin
    by_cases g : 100 * bpos l < 60 * Lz t
    · omega
    · have := hst (by omega)
      omega
  · have := hf hin
    by_cases g : 100 * bpos l < 60 * Lz t
    · omega
    · have := hst (by omega)
      omega
  · rcases hdLow s l sg e hrS (by omega) hin with g | g
    · omega
    · have c := hdCle hr (show l + 1 ≤ t + 100 by omega)
      omega

private theorem hdHigh (s : ℤ) (i : ℕ) (sg : Bool) (e : ℤ) (h : reading (i + 1) ≠ none)
    (hin : (sg, e) ∈ highTerms s i) :
    (rdD (rd i) - 2 ≤ e - s - cpos (i + 1) ∧ e - s - cpos (i + 1) ≤ rdD (rd i) + 1) ∨
      ((rd i).h ≠ .blank ∧ rdL (rd i) + 2 ≤ e - s - cpos (i + 1) ∧
        e - s - cpos (i + 1) ≤ rdL (rd i) + 3) ∨
      ((rd i).aux = false ∧
        ((sg = true ∧ (e = s + (bpos i - 1 + 3 * rdQ (rd i) / 2) ∨
              e = s + (bpos i - 1 + 3 * rdQ (rd i) / 2) + 1)) ∨
          (sg = false ∧ e = s + (bpos i - 1 + 3 * rdQ (rd i) / 2) + Kz i + 2))) := by
  unfold highTerms at hin
  rcases List.mem_append.mp hin with hin | hin
  · obtain ⟨e0, rfl, hin0⟩ := hdInShift hin
    have e1 : e0 + (s + cpos (i + 1)) - s - cpos (i + 1) = e0 := by ring
    rw [e1]
    have hok' := hdOk1 i h
    obtain ⟨-, -, -, -, ha, -⟩ := hdStep (hdNext i h)
    rcases List.mem_append.mp hin0 with hin | hin
    · left
      have one : (sg, e0) ∈ [((true : Bool), rdD (rd i) + 1)] →
          rdD (rd i) - 2 ≤ e0 ∧ e0 ≤ rdD (rd i) + 1 := by
        intro m
        obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
        omega
      unfold plusTerms at hin
      cases hh : (rd i).h <;> rw [hh] at hin <;> dsimp only at hin
      · cases hx : (rd (i + 1)).aux <;> rw [hx] at hin
        · simp only [Bool.false_eq_true, ↓reduceIte] at hin
          exact one hin
        · simp only [↓reduceIte] at hin
          obtain ⟨-, -, hM, hp⟩ := ha hx
          have hp2 := (hdOkPos hok').2.2.1
          rcases List.mem_cons.mp hin with m | m
          · obtain ⟨-, rfl⟩ := Prod.mk.inj m
            omega
          · split_ifs at m
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
              omega
            · exact absurd m List.not_mem_nil
      · exact one hin
      · exact one hin
    · right
      left
      unfold minusTerms at hin
      cases hh : (rd i).h <;> rw [hh] at hin <;> dsimp only at hin
      · exact absurd hin List.not_mem_nil
      · refine ⟨by simp, ?_⟩
        rcases List.mem_cons.mp hin with m | m
        · obtain ⟨-, rfl⟩ := Prod.mk.inj m
          omega
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
          omega
      · refine ⟨by simp, ?_⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hin)
        omega
  · right
    right
    unfold headTerms at hin
    cases ha : (rd i).aux <;> rw [ha] at hin
    · simp only [Bool.false_eq_true, ↓reduceIte] at hin
      refine ⟨rfl, ?_⟩
      rcases List.mem_cons.mp hin with m | m
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj m
        exact Or.inl ⟨rfl, Or.inl rfl⟩
      · rcases List.mem_cons.mp m with m | m
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj m
          exact Or.inl ⟨rfl, Or.inr rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
          exact Or.inr ⟨rfl, rfl⟩
    · simp only [↓reduceIte] at hin
      exact absurd hin List.not_mem_nil

private theorem hdQ (i : ℕ) (h : reading (i + 1) ≠ none) (hm : isMain i) :
    rdQ (rd i) = Kz i - 1 + rlen i := by
  have e := hdRq (hdCStep i h).1
  unfold isMain at hm
  rw [hm] at e
  simp only [Bool.false_eq_true, ↓reduceIte] at e
  unfold Kz
  omega

private theorem hdDf (i : ℕ) (h : reading (i + 1) ≠ none) :
    0 ≤ rdQ (rd i) ∧ rdD (rd i) = Mz i + 3 * rdQ (rd i) / 2 + 1 := by
  have g := hdNext i h
  unfold next at g
  split_ifs at g
  obtain ⟨o, ho, -⟩ := Option.bind_eq_some_iff.mp g
  obtain ⟨-, h1, h2⟩ := hdRead ho
  exact ⟨h1, h2⟩

private theorem hdGBefore (s : ℤ) (t i : ℕ) (sg : Bool) (e : ℤ) (ho : originPt t)
    (hb : bounded t) (hi : i < t) (hin : (sg, e) ∈ highTerms s i) :
    1000 * (e - s) ≤ 1001 * Lz t := by
  obtain ⟨hrt, hmt, -⟩ := ho
  have hrS : reading (i + 1) ≠ none := hdSomeLe hrt (by omega)
  have hD := hdDL hrt hmt hi
  have M := hdL t hb hmt
  have hbS : bounded (i + 1) := hdBoundedLe hb (by omega)
  have hbi : bounded i := hdBoundedLe hb (by omega)
  have c1 := countCSmall _ hbS
  have c2 := countCSmall _ hbi
  have a1 := hdAbs (cpos (i + 1))
  have a2 := hdAbs (cpos i)
  have mS := hdMle hrt (show i + 1 ≤ t by omega)
  have mI := hdMle hrt (show i ≤ t by omega)
  obtain ⟨hq, hDf⟩ := hdDf i hrS
  rcases hdHigh s i sg e hrS hin with g | ⟨-, g⟩ | ⟨ha, g⟩
  · omega
  · have hp := (hdOkPos (hdOk0 i hrS)).2.2.1
    unfold rdL at g
    unfold Mz at c1 c2 mS mI hDf M
    omega
  · have hlen := hdLen i hbS
    have N := hdL i hbi ha
    have hK := hdK (rd i)
    change 1 ≤ Kz i at hK
    have eq := hdQ i hrS ha
    unfold bpos at g
    have hmain : e - s ≤ cpos i + rdD (rd i) := by
      rcases g with ⟨-, g⟩ | ⟨-, g⟩ <;> omega
    omega

private theorem hdGAt (s : ℤ) (t : ℕ) (sg : Bool) (e : ℤ) (ho : originPt t)
    (hblank : (rd t).h = .blank) (hb : bounded (t + 100)) (hin : (sg, e) ∈ highTerms s t) :
    (sg = true ∧ |4 * (e - s) - 9 * Lz t| * 10000 ≤ 4 * Lz t) ∨
      (sg = false ∧ |4 * (e - s) - 15 * Lz t| * 10000 ≤ 4 * Lz t) ∨
      474 * Lz t ≤ 100 * (e - s) := by
  have hmt : isMain t := ho.2.1
  have hrS : reading (t + 1) ≠ none := hdReal hb (by omega)
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hbS : bounded (t + 1) := hdBoundedLe hb (by omega)
  have hK := highOriginK t hbt ho
  have aK := hdAbs (2 * Kz t - 3 * Lz t)
  have M := hdL t hbt hmt
  have hsm := hdSmall t ho hb
  obtain ⟨hq, hDf⟩ := hdDf t hrS
  have eq := hdQ t hrS hmt
  obtain ⟨-, hr, -⟩ := hdCStep t hrS
  rcases hdHigh s t sg e hrS hin with g | ⟨hne, -⟩ | ⟨-, g⟩
  · right
    right
    have := hdCposLow _ hrS
    omega
  · exact absurd hblank hne
  · have c26 := high26 t hbS hmt
    dsimp only at c26
    obtain ⟨p1, p2, -⟩ := c26
    have a1 := hdAbs (2 * (bpos t - 1 + 3 * rdQ (rd t) / 2) - 3 * Kz t)
    have a2 := hdAbs (2 * (bpos t - 1 + 3 * rdQ (rd t) / 2 + Kz t + 2) - 5 * Kz t)
    generalize bpos t - 1 + 3 * rdQ (rd t) / 2 = P at *
    rcases g with ⟨hsg, g⟩ | ⟨hsg, g⟩
    · left
      refine ⟨hsg, ?_⟩
      have : |4 * (e - s) - 9 * Lz t| ≤ 4 * Lz t / 10000 :=
        abs_le.mpr ⟨by omega, by omega⟩
      omega
    · right
      left
      refine ⟨hsg, ?_⟩
      have : |4 * (e - s) - 15 * Lz t| ≤ 4 * Lz t / 10000 :=
        abs_le.mpr ⟨by omega, by omega⟩
      omega

private theorem hdGAfter (s : ℤ) (t n i : ℕ) (sg : Bool) (e : ℤ) (ho : originPt t)
    (hblank : (rd t).h = .blank) (hn1 : t + 100 ≤ n) (hn2 : n ≤ t + 101) (hb : bounded n)
    (hti : t < i) (hin' : i < n) (hin : (sg, e) ∈ highTerms s i) :
    474 * Lz t ≤ 100 * (e - s) := by
  have hmt : isMain t := ho.2.1
  have hb100 : bounded (t + 100) := hdBoundedLe hb (by omega)
  have hrS : reading (i + 1) ≠ none := hdReal hb (by omega)
  have hri : reading i ≠ none := hdSomeLe hrS (by omega)
  have hrSt : reading (t + 1) ≠ none := hdSomeLe hrS (by omega)
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hbS : bounded (i + 1) := hdBoundedLe hb (by omega)
  have hbi : bounded i := hdBoundedLe hb (by omega)
  have hK := highOriginK t hbt ho
  have aK := hdAbs (2 * Kz t - 3 * Lz t)
  have M := hdL t hbt hmt
  have hsm := hdSmall t ho hb100
  obtain ⟨hq, hDf⟩ := hdDf t hrSt
  have eq := hdQ t hrSt hmt
  obtain ⟨-, hr, -⟩ := hdCStep t hrSt
  have DM := (hdD t hrSt).2
  have mi := hdMle hri (show t + 1 ≤ i by omega)
  have hDt : 4749 * Lz t ≤ 1000 * rdD (rd t) := by omega
  have hMi : 4749 * Lz t ≤ 1000 * Mz i := by omega
  have hc := hdCposLow _ hrS
  obtain ⟨hqi, hDi⟩ := hdDf i hrS
  obtain ⟨hri', hri1, -⟩ := hdCStep i hrS
  have hlen := hdLen i hbS
  obtain ⟨-, hp, -, hpm⟩ := hdOkPos (hdOk0 i hrS)
  cases ha : (rd i).aux with
  | true =>
    rcases hdHigh s i sg e hrS hin with g | ⟨-, g⟩ | ⟨hf, -⟩
    · omega
    · unfold rdL at g
      have er := hdRq hri'
      rw [ha] at er
      simp only [↓reduceIte] at er
      unfold Mz at hlen hMi
      omega
    · exact absurd (ha.symm.trans hf) (by simp)
  | false =>
    have hmi : isMain i := ha
    have hpm' := hpm ha
    obtain ⟨i', hnm⟩ := lenNextMain t (hdBoundedLe hb (by omega)) hmt
    have hi' : i' ≤ i := by
      rcases hnm.2.2.2 with h | ⟨h, hx⟩
      · omega
      · by_contra hc'
        have ei : i = t + 1 := by omega
        rw [ei] at ha
        exact absurd (ha.symm.trans hx) (by simp)
    have hti' : t < i' := by
      rcases hnm.2.2.2 with h | ⟨h, -⟩ <;> omega
    have hbi' : bounded i' := hdBoundedLe hb (by omega)
    have ho' := highNextBlank _ _ hbi' hnm hblank
    have hHL := high27Next t 0 i' (hdSZero ho) (by omega) hnm hbi'
    rw [show tL (0 + 1) = 2432 from rfl] at hHL
    have aHL := hdAbs (512 * Lz i' - 2432 * Lz t)
    have hK' := highOriginK i' hbi' ho'
    have aK' := hdAbs (2 * Kz i' - 3 * Lz i')
    have big : 4749 * Lz t ≤ 1000 * Lz i ∧ 317 * Lz t ≤ 100 * Kz i := by
      by_cases E : i' = i
      · rw [E] at aHL hK' aK' hHL
        omega
      · have hrS' : reading (i' + 1) ≠ none := hdSomeLe hrS (by omega)
        have hm' : isMain i' := ho'.2.1
        obtain ⟨hq', hD'⟩ := hdDf i' hrS'
        have eq' := hdQ i' hrS' hm'
        obtain ⟨-, hr', -⟩ := hdCStep i' hrS'
        have DM' := (hdD i' hrS').2
        have mi' := hdMle hri (show i' + 1 ≤ i by omega)
        have N5 := hdL i' hbi' hm'
        have N := hdL i hbi hmi
        have : 22 * Lz t ≤ Mz i := by omega
        omega
    have N := hdL i hbi hmi
    have hKi := hdK (rd i)
    change 1 ≤ Kz i at hKi
    have eqi := hdQ i hrS hmi
    rcases hdHigh s i sg e hrS hin with g | ⟨-, g⟩ | ⟨-, g⟩
    · omega
    · unfold rdL at g
      unfold Mz at hlen hMi N
      omega
    · have c26 := (high26 i hbS hmi)
      dsimp only at c26
      have p1 := c26.1
      have a1 := hdAbs (2 * (bpos i - 1 + 3 * rdQ (rd i) / 2) - 3 * Kz i)
      generalize bpos i - 1 + 3 * rdQ (rd i) / 2 = P at *
      rcases g with ⟨-, g⟩ | ⟨-, g⟩ <;> omega

theorem head72G (s : ℤ) (n t : ℕ) (l0 : List Term) (sg : Bool) (e : ℤ) :
    originPt t → (rd t).h = .blank →
      t + 100 ≤ n → n ≤ t + 101 → bounded n →
      (n : ℤ) + 2 ≤ s → x0Rep l0 →
      (sg, e) ∈ GTerms s n l0 →
      1000 * (e - s) ≤ 1001 * Lz t ∨
        (sg = true ∧ |4 * (e - s) - 9 * Lz t| * 10000 ≤ 4 * Lz t) ∨
        (sg = false ∧ |4 * (e - s) - 15 * Lz t| * 10000 ≤ 4 * Lz t) ∨
        474 * Lz t ≤ 100 * (e - s) := by
  intro ho hblank hn1 hn2 hb _ hx hin
  have hrt := ho.1
  have hmt := ho.2.1
  unfold GTerms at hin
  rcases List.mem_append.mp hin with hin | hin
  · left
    obtain ⟨e0, rfl, hin0⟩ := hdInShift hin
    have hx0 := (hx.2.1 _ hin0).2
    change e0 ≤ L0 at hx0
    have hbt : bounded t := hdBoundedLe hb (by omega)
    have hL := hdLpos t hbt hmt
    have g := hdLz0Le t hrt hmt
    rw [hdReading0.2.2.2.1] at g
    omega
  · obtain ⟨i, hi, hin⟩ := List.mem_flatMap.mp hin
    have hi' := List.mem_range.mp hi
    rcases Nat.lt_trichotomy i t with c | c | c
    · exact Or.inl (hdGBefore s t i sg e ho (hdBoundedLe hb (by omega)) c hin)
    · rw [c] at hin
      exact Or.inr (hdGAt s t sg e ho hblank (hdBoundedLe hb hn1) hin)
    · exact Or.inr (Or.inr (Or.inr (hdGAfter s t n i sg e ho hblank hn1 hn2 hb c hi' hin)))

theorem head72First (t : ℕ) :
    originPt t → (rd t).h = .blank → head33 t → bounded (t + 100) →
      stops (t + 100) 3751 1000 (Lz t) := by
  intro ho hblank h33 hb
  have hmt := ho.2.1
  apply hdStops _ _ _ _ (by norm_num)
  intro R
  obtain ⟨l0, hx⟩ := hdX0
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hbS : bounded (t + 1) := hdBoundedLe hb (by omega)
  have hL := hdLpos t hbt hmt
  have h29 := high29 t (t + 100) ho (by omega) (by omega) hb
  have hK := highOriginK t hbt ho
  have aK := hdAbs (2 * Kz t - 3 * Lz t)
  have c26 := high26 t hbS hmt
  dsimp only at c26
  have p2 := c26.2.1
  have a2 := hdAbs (2 * (bpos t - 1 + 3 * rdQ (rd t) / 2 + Kz t + 2) - 5 * Kz t)
  have hsm := hdSmall t ho hb
  have hr : reading (t + 100) ≠ none := lenReal _ hb
  have hc0 := hdCposLow _ hr
  have hv : (false, (t : ℤ) + 103 + (bpos t - 1 + 3 * rdQ (rd t) / 2) + Kz t + 2) ∈
      WTerms ((t : ℤ) + 103) (t + 100) (t + 100) l0 := by
    apply hdWHead (t := t) (by omega)
    unfold headTerms
    have ha : (rd t).aux = false := hmt
    rw [ha]
    simp
  generalize bpos t - 1 + 3 * rdQ (rd t) / 2 = P at *
  have hn2 : ((t + 100 : ℕ) : ℤ) + 2 ≤ (t : ℤ) + 103 := by omega
  have h33' : 100 * cpos (t + 100) ≤ 79 * Lz t := h33
  refine hdIso ((t : ℤ) + 103) (t + 100) l0 ((t : ℤ) + 103 + P + Kz t + 2) (Lz t / 2000)
    hb (by omega) hn2 hx hv (fun e he ↦ ?_) (by omega) (by omega)
    (hdReachesLe R (by omega))
  rcases hdWCases he with hG | ⟨l, hl, hS⟩
  · have G := head72G _ (t + 100) t l0 true e ho hblank le_rfl (by omega) hb hn2 hx hG
    rcases G with g | ⟨-, g⟩ | ⟨g, -⟩ | g
    · omega
    · have := hdAbs (4 * (e - ((t : ℤ) + 103)) - 9 * Lz t)
      omega
    · exact absurd g (by simp)
    · omega
  · obtain ⟨f1, -, f3⟩ := head35 ((t : ℤ) + 103) t l true e ho hblank h33 hb hl le_rfl
    rcases hS with hS | hS
    · have := f3 hS
      omega
    · have := f1 hS
      omega

theorem head72_36 (s : ℤ) (t : ℕ) :
    originPt t → (rd t).h = .blank → head33 t →
      bounded (t + 101) → reaches (t + 101) (3752 * Lz t / 1000) →
      (t : ℤ) + 103 ≤ s →
      let L := Lz t
      let a := cpos (t + 100)
      let b := bpos (t + 100)
      14 * L < 10 * b ∧ 1000 * b < 2251 * L ∧
        |10000 * b - 22500 * L| < 6 * L ∧
        10000 * b > 15000 * L + 6000 * a - 5 * L ∧
        ∃ y,
          a < y ∧ 1248 * L < 1000 * y ∧ 1000 * y < 1252 * L ∧
            |10000 * (5 * b - 3 * y) - 75000 * L| < 22 * L ∧
            zTestBit (Zs s (t + 100)) (s + y - 2) = true := by
  intro ho hblank h33 hb hreach hs L a b
  have hmt := ho.2.1
  have hb0 : bounded (t + 100) := hdBoundedLe hb (by omega)
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hbS : bounded (t + 1) := hdBoundedLe hb (by omega)
  have hr0 : reading (t + 100) ≠ none := lenReal _ hb0
  have hrS : reading (t + 100 + 1) ≠ none := hdReal hb le_rfl
  have hb3 : 1000 * b < 3751 * L := (hdStopsB hr0 (head72First t ho hblank h33 hb0)).2
  obtain ⟨l0, hx⟩ := hdX0
  have hL : 10 ^ 30 < L := hdLpos t hbt hmt
  have hB : Bn (t + 101) * 10 ^ 16 < L := high29 t (t + 101) ho (by omega) (by omega) hb
  have hsm : ((t : ℤ) + 200) * 10 ^ 20 < L := hdSmall t ho hb0
  have hK := highOriginK t hbt ho
  have aK : -|2 * Kz t - 3 * L| ≤ 2 * Kz t - 3 * L ∧ 2 * Kz t - 3 * L ≤ |2 * Kz t - 3 * L| :=
    hdAbs _
  change |2 * Kz t - 3 * L| * 10 ^ 9 < 2 * L at hK
  have c26 := high26 t hbS hmt
  dsimp only at c26
  have p2 := c26.2.1
  change |2 * (bpos t - 1 + 3 * rdQ (rd t) / 2 + Kz t + 2) - 5 * Kz t| * 10 ^ 8 ≤ 2 * L at p2
  have a2 := hdAbs (2 * (bpos t - 1 + 3 * rdQ (rd t) / 2 + Kz t + 2) - 5 * Kz t)
  have hc0 : -((t + 100 : ℕ) : ℤ) ≤ a := hdCposLow _ hr0
  obtain ⟨hsr, hr1, hcs⟩ := hdCStep _ hrS
  have hj := hdStJ (rd (t + 100 + 1))
  have ea : cpos (t + 100) = a := rfl
  have eb : bpos (t + 100) = b := rfl
  have er : rlen (t + 100) = b - a := by
    change rlen (t + 100) = cpos (t + 100) + rlen (t + 100) - cpos (t + 100)
    ring
  have ecn : cpos (t + 101) ≤ b := by
    change cpos (t + 100 + 1) ≤ b
    rw [hcs, eb]
    omega
  have h33' : 100 * a ≤ 79 * L := h33
  have hn2 : ((t + 101 : ℕ) : ℤ) + 2 ≤ s := by omega
  have hv : (false, s + (bpos t - 1 + 3 * rdQ (rd t) / 2) + Kz t + 2) ∈
      WTerms s (t + 101) (t + 101) l0 := by
    apply hdWHead (t := t) (by omega)
    unfold headTerms
    have ha : (rd t).aux = false := hmt
    rw [ha]
    simp
  generalize bpos t - 1 + 3 * rdQ (rd t) / 2 = P at *
  have hvs : 37499 * L ≤ 10000 * (s + P + Kz t + 2 - s) ∧
      10000 * (s + P + Kz t + 2 - s) ≤ 37501 * L := by omega
  generalize s + P + Kz t + 2 = v at *
  clear p2 a2 hK aK
  have hG : ∀ e, (true, e) ∈ GTerms s (t + 101) l0 →
      1000 * (e - s) ≤ 1001 * L ∨ (-(4 * L) ≤ 10000 * (4 * (e - s) - 9 * L) ∧
        10000 * (4 * (e - s) - 9 * L) ≤ 4 * L) ∨ 474 * L ≤ 100 * (e - s) := by
    intro e he
    have G := head72G s (t + 101) t l0 true e ho hblank (by omega) le_rfl hb hn2 hx he
    rcases G with g | ⟨-, g⟩ | ⟨g, -⟩ | g
    · exact Or.inl g
    · change |4 * (e - s) - 9 * L| * 10000 ≤ 4 * L at g
      have := hdAbs (4 * (e - s) - 9 * L)
      exact Or.inr (Or.inl (by omega))
    · exact absurd g (by simp)
    · exact Or.inr (Or.inr g)
  have hold : ∀ e l, l < t + 100 →
      (true, e) ∈ lowTerms s l ∨ (true, e) ∈ vtermsAt s l →
      100 * (e - s) < 145 * L + 60 * a := by
    intro e l hl he
    obtain ⟨f1, -, f3⟩ := head35 s t l true e ho hblank h33 hb0 hl hs
    rcases he with he | he
    · have h80 : 100 * (e - s) < 80 * L := f3 he
      omega
    · exact f1 he
  have hlow : ∀ e, (true, e) ∈ lowTerms s (t + 100) → e - s ≤ b + 2 := by
    intro e he
    rcases hdLow s (t + 100) true e hrS (by omega) he with g | g
    · rw [eb] at g
      omega
    · rw [hcs, eb] at g
      omega
  have hnv : ∀ e, (true, e) ∈ vtermsAt s (t + 100) → 2 * (e - s) ≤ 5 * b - 3 * a :=
    fun e he ↦ (head14Terms s (t + 100) e hrS (by omega)).1 he
  have hsplit : ∀ e, (true, e) ∈ WTerms s (t + 101) (t + 101) l0 →
      (true, e) ∈ GTerms s (t + 101) l0 ∨ 100 * (e - s) < 145 * L + 60 * a ∨
        (true, e) ∈ lowTerms s (t + 100) ∨ (true, e) ∈ vtermsAt s (t + 100) := by
    intro e he
    rcases hdWCases he with g | ⟨l, hl, g⟩
    · exact Or.inl g
    · right
      by_cases E : l = t + 100
      · rw [E] at g
        exact Or.inr g
      · exact Or.inl (hold e l (by omega) g)
  have H1 : 14 * L < 10 * b := by
    by_contra hle
    refine hdIso s (t + 101) l0 v (L / 2000) hb (by omega) hn2 hx hv (fun e he ↦ ?_)
      (by omega) (by omega) (hdReachesLe hreach (by change _ ≤ 3752 * L / 1000; omega))
    rcases hsplit e he with g | g | g | g
    · rcases hG e g with g | g | g <;> omega
    · omega
    · have := hlow e g
      omega
    · have := hnv e g
      omega
  have H2 : (-(5 * L) ≤ 10000 * b - 22500 * L ∧ 10000 * b - 22500 * L ≤ 5 * L) ∨
      10000 * b < 14505 * L + 6000 * a := by
    by_cases hex : ∃ e, (true, e) ∈ WTerms s (t + 101) (t + 100) l0 ∧
        s + b - L / 2500 ≤ e ∧ e ≤ s + b + L / 2500
    · obtain ⟨e, he, hrg⟩ := hex
      rcases hdWCases he with g | ⟨l, hl, g⟩
      · left
        rcases hG e g with g | g | g <;> omega
      · right
        have := hold e l hl g
        omega
    · exfalso
      obtain ⟨b', e', hlt⟩ := count53 s (t + 101) (t + 100) l0 (L / 2500) hb (by omega) hn2 hx
        (by rw [ea, eb]; omega) (by omega) fun e he ↦ by
          rw [eb]
          by_contra hc
          exact hex ⟨e, he, by omega, by omega⟩
      have h1 : 3752 * L / 1000 ≤ b' := hreach b' e'
      rw [eb] at hlt
      omega
  have H2' : 1000 * b < 2251 * L := by omega
  have H3 : ∃ e, (true, e) ∈ vtermsAt s (t + 100) ∧
      -(9 * L) ≤ 10000 * (e - s) - 37500 * L ∧ 10000 * (e - s) - 37500 * L ≤ 9 * L := by
    by_cases hex : ∃ e, (true, e) ∈ WTerms s (t + 101) (t + 101) l0 ∧
        v - 8 * L / 10000 ≤ e ∧ e ≤ v + 8 * L / 10000
    · obtain ⟨e, he, hrg⟩ := hex
      rcases hsplit e he with g | g | g | g
      · exfalso
        rcases hG e g with g | g | g <;> omega
      · exfalso
        omega
      · have := hlow e g
        exfalso
        omega
      · exact ⟨e, g, by omega, by omega⟩
    · exfalso
      refine hdIso s (t + 101) l0 v (8 * L / 10000) hb (by omega) hn2 hx hv (fun e he ↦ ?_)
        (by omega) (by omega) (hdReachesLe hreach (by change _ ≤ 3752 * L / 1000; omega))
      by_contra hc
      exact hex ⟨e, he, by omega, by omega⟩
  obtain ⟨e, he, he3⟩ := H3
  obtain ⟨V, g, v1, v2, v3, -, bm, ba, hg⟩ := hdVterm s (t + 100) true e hrS he
  have G : e = s + b - 1 + 3 * V / 2 ∨ e = s + b - 1 + 3 * V / 2 + 1 := by
    rcases hg with ⟨-, hg⟩ | ⟨hg, -⟩
    · exact hg
    · exact absurd hg (by simp)
  rw [er] at v3 bm ba
  have hy : -(22 * L) < 10000 * (5 * b - 3 * (b - V)) - 75000 * L ∧
      10000 * (5 * b - 3 * (b - V)) - 75000 * L < 22 * L := by omega
  have hay : a ≤ b - V := by omega
  have hb5 : 10000 * b > 15000 * L + 6000 * a - 5 * L := by omega
  have hb6 : -(6 * L) < 10000 * b - 22500 * L ∧ 10000 * b - 22500 * L < 6 * L := by omega
  have hy1 : 1248 * L < 1000 * (b - V) := by omega
  have hy2 : 1000 * (b - V) < 1252 * L := by omega
  refine ⟨H1, H2', abs_lt.mpr hb6, hb5, b - V, by omega, hy1, hy2, abs_lt.mpr hy, ?_⟩
  have hbit : zTestBit (stX (rd (t + 100))) (b - a - V - 2) = true := by
    cases ha : (rd (t + 100)).aux
    · exact bm ha
    · exact ba ha (by omega)
  rw [hdZTest] at hbit ⊢
  obtain ⟨h0, hbit⟩ := hbit
  have hsa : 0 ≤ s + a := by omega
  refine ⟨by omega, ?_⟩
  unfold Zs
  rw [ea, show s + (b - V) - 2 = (s + a) + (b - a - V - 2) by ring, hdPow2Add hsa h0,
    Int.mul_ediv_mul_of_pos _ _ (hdPow2Pos hsa)]
  exact hbit

private theorem hdSumCons (x : Term) (l : List Term) :
    termsSum (x :: l) = termVal x + termsSum l := rfl

private theorem hdSumFilter (f : Term → Bool) (l : List Term) :
    termsSum l = termsSum (l.filter f) + termsSum (l.filter fun x ↦ !f x) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons, List.filter_cons]
    cases h : f x <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdSumCons] <;>
      omega

private theorem hdSumDvd (N : ℤ) (l : List Term) (hN : 0 ≤ N) (h : ∀ x ∈ l, N ≤ x.2) :
    pow2 N ∣ termsSum l := by
  induction l with
  | nil => exact dvd_zero _
  | cons x l ih =>
    rw [hdSumCons]
    refine dvd_add ?_ (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    have d := hdPow2Dvd hN (h x List.mem_cons_self)
    unfold termVal
    split_ifs
    · exact d
    · exact d.neg_right

private theorem hdSumAbs (E : ℤ) (l : List Term) (h : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2 ≤ E) :
    |termsSum l| ≤ (l.length : ℤ) * pow2 E := by
  induction l with
  | nil =>
    change |(0 : ℤ)| ≤ (0 : ℤ) * pow2 E
    simp
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have ht : |termVal x| ≤ pow2 E := by
      have m := hdPow2Mono h1.2
      have p := hdPow2Nonneg x.2
      unfold termVal
      split_ifs
      · rwa [abs_of_nonneg p]
      · rwa [abs_neg, abs_of_nonneg p]
    rw [hdSumCons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (abs_add_le _ _).trans (add_le_add h2 ht)

theorem head72GMod (s : ℤ) (t : ℕ) :
    originPt t → (rd t).h = .blank → bounded (t + 101) → (t : ℤ) + 103 ≤ s →
      let T := 224 * Lz t / 100
      ∃ g, pow2 (s + T) ∣ Gv s (t + 101) - g ∧ |g| < pow2 (s + 1002 * Lz t / 1000) := by
  intro ho hblank hb hs T
  have hmt := ho.2.1
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hL := hdLpos t hbt hmt
  have h29 := high29 t (t + 101) ho (by omega) (by omega) hb
  obtain ⟨l0, hx⟩ := hdX0
  have hn2 : ((t + 101 : ℕ) : ℤ) + 2 ≤ s := by omega
  obtain ⟨hok, hsum⟩ := countWSum s (t + 101) 0 l0 hb (by omega) hn2 hx
  have hlen := countWLength s (t + 101) 0 l0 hb (by omega) hn2 hx
  have eL : WTerms s (t + 101) 0 l0 = GTerms s (t + 101) l0 := by
    unfold WTerms
    rw [List.range_zero, List.flatMap_nil, List.append_nil]
  rw [eL] at hok hsum hlen
  have eG : Wv s (t + 101) 0 = Gv s (t + 101) := by
    unfold Wv Gv
    rw [hdZsumZero]
    ring
  rw [eG] at hsum
  have hGT := fun sg e ↦ head72G s (t + 101) t l0 sg e ho hblank (by omega) le_rfl hb hn2 hx
  generalize GTerms s (t + 101) l0 = l at *
  obtain ⟨M, hMdef⟩ : ∃ M, M = s + 1001 * Lz t / 1000 := ⟨_, rfl⟩
  have eT : T = 224 * Lz t / 100 := rfl
  have hT : 0 ≤ s + T := by omega
  have hM : 0 ≤ M := by omega
  refine ⟨termsSum (l.filter fun x ↦ decide (x.2 ≤ M)), ?_, ?_⟩
  · have e := hdSumFilter (fun x ↦ decide (x.2 ≤ M)) l
    rw [← hsum, e, add_sub_cancel_left]
    refine hdSumDvd _ _ hT fun x hx' ↦ ?_
    obtain ⟨hin, hf⟩ := List.mem_filter.mp hx'
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at hf
    obtain ⟨sg, e⟩ := x
    change ¬e ≤ M at hf
    change s + T ≤ e
    rcases hGT sg e hin with g | ⟨-, g⟩ | ⟨-, g⟩ | g
    · omega
    · have := hdAbs (4 * (e - s) - 9 * Lz t)
      omega
    · have := hdAbs (4 * (e - s) - 15 * Lz t)
      omega
    · omega
  · have a : |termsSum (l.filter fun x ↦ decide (x.2 ≤ M))| ≤
        ((l.filter fun x ↦ decide (x.2 ≤ M)).length : ℤ) * pow2 M := by
      refine hdSumAbs _ _ fun x hx' ↦ ?_
      obtain ⟨hin, hf⟩ := List.mem_filter.mp hx'
      exact ⟨hok x hin, of_decide_eq_true hf⟩
    have fl := List.length_filter_le (fun x : Term ↦ decide (x.2 ≤ M)) l
    generalize (l.filter fun x ↦ decide (x.2 ≤ M)) = m at *
    have hc : (m.length : ℤ) < Bn (t + 101) := by omega
    have hc0 : (0 : ℤ) ≤ (m.length : ℤ) := Int.natCast_nonneg _
    have pc := hdLtPow2 hc0
    have pM := hdPow2Pos hM
    have q : (m.length : ℤ) * pow2 M < pow2 (m.length : ℤ) * pow2 M :=
      mul_lt_mul_of_pos_right pc pM
    rw [← hdPow2Add hc0 hM] at q
    have q' := hdPow2Mono (show (m.length : ℤ) + M ≤ s + 1002 * Lz t / 1000 by omega)
    omega

private theorem hdPiWeight (t base : ℤ) (l : List Segment) :
    ∀ c : ℤ, (∀ s ∈ l, 2 ≤ s.1) → 0 ≤ base → c = 1 ∨ c = 3 →
      piT t (segWeight base c l) ≤ segWidths l := by
  induction l with
  | nil =>
    intro c _ _ _
    rw [segWeight, segWidths, hdPiZero]
  | cons g l ih =>
    intro c F hb hc
    have F1 := F g List.mem_cons_self
    have F2 : ∀ s ∈ l, 2 ≤ s.1 := fun s hs ↦ F s (List.mem_cons_of_mem _ hs)
    rw [segWeight, segWidths]
    have hk := hdSegK g
    have hs := hdSegLen F
    have hP : 0 ≤ base + 3 * segLen (g :: l) / 2 := by omega
    generalize base + 3 * segLen (g :: l) / 2 = P at *
    have h4 := hdPow2Mono (show 2 ≤ segK g + 2 by omega)
    have e2 : pow2 2 = 4 := rfl
    have hm : 0 ≤ pow2 (segK g + 2) - c ∧ pow2 (segK g + 2) - c < pow2 (segK g + 2) := by omega
    have a := countPiAdd t ((pow2 (segK g + 2) - c) * pow2 P) (segWeight base 1 l)
    have b := ih 1 F2 hb (Or.inl rfl)
    have d : piT t ((pow2 (segK g + 2) - c) * pow2 P) ≤ segK g + 2 := by
      have mp := mul_nonneg hm.1 (hdPow2Nonneg P)
      have d1 := hdPiLeOnes t mp
      rw [mul_comm, hdOnesShift hP hm.1] at d1
      rw [mul_comm]
      have d2 := hdOnesLt (n := segK g + 2) (by omega) hm.1 hm.2
      omega
    omega

private theorem hdModMod (x : ℤ) {A B : ℤ} (hA : 0 ≤ A) (h : A ≤ B) :
    x % pow2 B % pow2 A = x % pow2 A :=
  Int.emod_emod_of_dvd x (hdPow2Dvd hA h)

private theorem hdVsegsLen (l : ℕ) (hb : bounded (l + 1)) :
    ((vsegs (rd l)).length : ℤ) ≤ 1020 * pow2 (max 0 ((l : ℤ) - 100)) := by
  have hrS : reading (l + 1) ≠ none := hdReal hb le_rfl
  have hbl : bounded l := hdBoundedLe hb (by omega)
  have hr := (hdCStep l hrS).1
  have h := (count51Read _ _ _ (hdOk0 l hrS) hr (countOmegaX l hbl)).2
  have p := hdPow2Pos (le_max_left 0 ((l : ℤ) - 100))
  have q : (vsegs (rd l)).length ≤ (readSegs (rd l)).length := by
    unfold vsegs
    split_ifs
    · exact le_rfl
    · rw [List.length_tail]
      omega
  omega

private theorem hdUVU (s : ℤ) (t : ℕ) (T : ℤ) (ho : originPt t) (hb : bounded (t + 101))
    (hs : (t : ℤ) + 103 ≤ s) (h33 : 100 * cpos (t + 100) ≤ 79 * Lz t)
    (hT : 22400 * Lz t - 10000 < 10000 * T ∧ 10000 * T ≤ 22400 * Lz t)
    (hTb : T ≤ bpos (t + 100)) :
    ones (Wv s (t + 101) (t + 100) % pow2 (s + T)) < Bn (t + 101) := by
  have hmt := ho.2.1
  have hb0 : bounded (t + 100) := hdBoundedLe hb (by omega)
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hr0 : reading (t + 100) ≠ none := lenReal _ hb0
  have hrS : reading (t + 100 + 1) ≠ none := hdReal hb le_rfl
  have hL := hdLpos t hbt hmt
  have hn2 : ((t + 101 : ℕ) : ℤ) + 2 ≤ s := by omega
  have hc0 := hdCposLow _ hr0
  have hsr := (hdCStep _ hrS).1
  have eb : bpos (t + 100) = cpos (t + 100) + rlen (t + 100) := rfl
  have hsT : 0 ≤ s + T := by omega
  have eU : Wv s (t + 101) (t + 100) % pow2 (s + T) = Zs s (t + 100) % pow2 (s + T) := by
    have e := (count23 s (t + 101) (t + 100) hb (by omega) hn2).1
    have r : s + T ≤ s + bpos (t + 100) := by omega
    rw [← hdModMod (Wv s (t + 101) (t + 100)) hsT r, e, hdModMod _ hsT r]
  have hBS : Bn (t + 101) = 2 * (10 ^ 8 * pow2 (t : ℤ)) := by
    have e : max 0 (((t + 101 : ℕ) : ℤ) - 100) = (t : ℤ) + 1 := by omega
    unfold Bn
    rw [e, hdPow2Succ (Int.natCast_nonneg t)]
    ring
  have ht2 := hdPow2Pos (Int.natCast_nonneg t)
  rw [eU, ← hdPi _ hsT]
  unfold Zs
  have eT : s + T = (s + cpos (t + 100)) + (T - cpos (t + 100)) := by ring
  rw [eT, hdPiShift _ (by omega) (by omega)]
  have F := hdFew (t + 100) (T - cpos (t + 100)) hb0 (by omega) (by omega) fun r er ↦ by
    rw [hsr] at er
    obtain rfl := Option.some.inj er
    omega
  have e : max 0 (((t + 100 : ℕ) : ℤ) - 100) = (t : ℤ) := by omega
  rw [e] at F
  unfold xz at F
  rw [hBS]
  generalize ones (stX (rd (t + 100)) % pow2 (T - cpos (t + 100))) = o at *
  generalize pow2 (t : ℤ) = q at *
  omega

private theorem hdUVV (s : ℤ) (t : ℕ) (T : ℤ) (ho : originPt t) (hb : bounded (t + 101))
    (hs : (t : ℤ) + 103 ≤ s) (h33 : 100 * cpos (t + 100) ≤ 79 * Lz t) (hsT : 0 ≤ s + T) :
    1000 * ones (zsum (Vt s) (t + 100) % pow2 (s + T)) < 791 * Lz t := by
  have hb0 : bounded (t + 100) := hdBoundedLe hb (by omega)
  have hr0 : reading (t + 100) ≠ none := lenReal _ hb0
  have h29 := high29 t (t + 101) ho (by omega) (by omega) hb
  have hsm := hdSmall t ho hb0
  rw [← hdPi _ hsT]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, f = fun i : ℕ ↦ 1020 * pow2 (max 0 ((i : ℤ) - 100)) :=
    ⟨_, rfl⟩
  have p1 : piT (s + T) (zsum (Vt s) (t + 100)) ≤
      zsum (fun l ↦ (rlen l - stJ (rd (l + 1))) + (2 + 2 * f l)) (t + 100) := by
    refine hdPiZsum _ _ _ _ fun l hl ↦ ?_
    have hbSl : bounded (l + 1) := hdBoundedLe hb0 (by omega)
    have hrSl : reading (l + 1) ≠ none := hdReal hbSl le_rfl
    have hrl : reading l ≠ none := hdSomeLe hrSl (by omega)
    have cl := hdCposLow l hrl
    obtain ⟨hrr, hr1l, -⟩ := hdCStep l hrSl
    have W : piT (s + T) (Vt s l) ≤ segWidths (vsegs (rd l)) := by
      unfold Vt
      refine hdPiWeight _ _ _ _ (fun x hx ↦ ?_) ?_ ?_
      · unfold vsegs at hx
        split_ifs at hx
        · exact hdSegs _ x hx
        · exact hdSegs _ x (List.mem_of_mem_tail hx)
      · unfold bpos
        omega
      · unfold vc
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
    have c15 := coord15 _ _ _ T (hdNext l hrSl) hrr
    dsimp only at c15
    have C := c15.1
    have Nl := hdVsegsLen l hbSl
    have hj := hdStJ (rd (l + 1))
    have ef : f l = 1020 * pow2 (max 0 ((l : ℤ) - 100)) := by rw [hf]
    omega
  have esum : zsum (fun l ↦ (rlen l - stJ (rd (l + 1))) + (2 + 2 * f l)) (t + 100) =
      zsum (fun l ↦ rlen l - stJ (rd (l + 1))) (t + 100) +
        (2 * ((t + 100 : ℕ) : ℤ) + 2 * zsum f (t + 100)) := by
    rw [hdZsum, hdZsum, hdZsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, ← Finset.mul_sum, nsmul_eq_mul, mul_comm _ (2 : ℤ)]
  rw [esum, ← countCSum (t + 100) hr0] at p1
  have om := countOmegaTotal (t + 99)
  rw [← hf, show t + 99 + 1 = t + 100 from rfl] at om
  have bm : Bn (t + 99) ≤ Bn (t + 101) := by
    unfold Bn
    exact mul_le_mul_of_nonneg_left (hdPow2Mono (by omega)) (by norm_num)
  generalize zsum f (t + 100) = Y at *
  generalize piT (s + T) (zsum (Vt s) (t + 100)) = X at *
  omega

private theorem hdDvdMod (x m : ℤ) : m ∣ x % m - x :=
  ⟨-(x / m), by rw [Int.emod_def]; ring⟩

private theorem hdUVd (s : ℤ) (t : ℕ) (N : ℤ) (ho : originPt t) (hblank : (rd t).h = .blank)
    (h33 : head33 t) (hb : bounded (t + 101)) (hs : (t : ℤ) + 103 ≤ s) :
    ∃ d, |d| < pow2 (s + 81 * Lz t / 100) ∧
      pow2 N ∣ Wv s (t + 101) (t + 100) % pow2 N + zsum (Vt s) (t + 100) % pow2 N
        - Gv s (t + 101) - d := by
  have hmt := ho.2.1
  have hb0 : bounded (t + 100) := hdBoundedLe hb (by omega)
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hr0 : reading (t + 100) ≠ none := lenReal _ hb0
  have hL := hdLpos t hbt hmt
  have hsm := hdSmall t ho hb0
  have hn2 : ((t + 101 : ℕ) : ℤ) + 2 ≤ s := by omega
  have h33' : 100 * cpos (t + 100) ≤ 79 * Lz t := h33
  obtain ⟨df, hdf⟩ : ∃ df : ℕ → ℤ, df = fun l : ℕ ↦
      dlt l * pow2 (s + cpos (l + 1)) - Zs s l % pow2 (s + bpos l) := ⟨_, rfl⟩
  refine ⟨zsum df (t + 100), ?_, ?_⟩
  · obtain ⟨M, hMdef⟩ : ∃ M, M = 791 * Lz t / 1000 := ⟨_, rfl⟩
    have hM0 : 0 ≤ s + M := by omega
    have a : |zsum df (t + 100)| ≤ ((t + 100 : ℕ) : ℤ) * (5 * pow2 (s + M)) := by
      rw [hdZsum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have c := Finset.sum_le_card_nsmul (Finset.range (t + 100)) (fun i ↦ |df i|)
        (5 * pow2 (s + M)) fun l hl ↦ by
          have hl' := Finset.mem_range.mp hl
          have hbl : bounded (l + 1) := hdBoundedLe hb0 (by omega)
          have hrSl : reading (l + 1) ≠ none := hdReal hbl le_rfl
          have hrl : reading l ≠ none := hdSomeLe hrSl (by omega)
          have cl := hdCposLow l hrl
          have cSl := hdCposLow _ hrSl
          have hr1l := (hdCStep l hrSl).2.1
          have bl := (head72Old t l ho hblank h33 hb0 hl').1
          have cm := hdCle hr0 (show l + 1 ≤ t + 100 by omega)
          have hd := coord12 _ _ (hdNext l hrSl)
          change -pow2 (stJ (rd (l + 1))) ≤ dlt l ∧ dlt l < pow2 (stJ (rd (l + 1))) at hd
          have hj := hdStJ (rd (l + 1))
          have hj4 := hdPow2Mono (show stJ (rd (l + 1)) ≤ 2 by omega)
          have e2 : pow2 2 = 4 := rfl
          have q1 := hdPow2Mono (show s + cpos (l + 1) ≤ s + M by omega)
          have q2 := hdPow2Mono (show s + bpos l ≤ s + M by omega)
          have q3 := hdPow2Nonneg (s + cpos (l + 1))
          have q4 : 0 < pow2 (s + bpos l) := hdPow2Pos (by unfold bpos; omega)
          have q5 := Int.emod_nonneg (Zs s l) q4.ne'
          have q5' := Int.emod_lt_of_pos (Zs s l) q4
          have q6 : |dlt l * pow2 (s + cpos (l + 1))| ≤ 4 * pow2 (s + cpos (l + 1)) := by
            rw [abs_mul, abs_of_nonneg q3]
            exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega, by omega⟩) q3
          have q7 := hdAbs (dlt l * pow2 (s + cpos (l + 1)))
          have ed : df l = dlt l * pow2 (s + cpos (l + 1)) - Zs s l % pow2 (s + bpos l) := by
            rw [hdf]
          rw [ed]
          exact abs_le.mpr ⟨by omega, by omega⟩
      rwa [Finset.card_range, nsmul_eq_mul] at c
    have hn : (0 : ℤ) ≤ 5 * ((t + 100 : ℕ) : ℤ) := by positivity
    have c1 := hdLtPow2 hn
    have pM := hdPow2Pos hM0
    have B : 5 * ((t + 100 : ℕ) : ℤ) * pow2 (s + M) <
        pow2 (5 * ((t + 100 : ℕ) : ℤ)) * pow2 (s + M) := mul_lt_mul_of_pos_right c1 pM
    rw [← hdPow2Add hn hM0] at B
    have C := hdPow2Mono
      (show 5 * ((t + 100 : ℕ) : ℤ) + (s + M) ≤ s + 81 * Lz t / 100 by omega)
    have e : ((t + 100 : ℕ) : ℤ) * (5 * pow2 (s + M)) =
        5 * ((t + 100 : ℕ) : ℤ) * pow2 (s + M) := by ring
    omega
  · have Id : ∀ k, k ≤ t + 100 →
        Wv s (t + 101) k + zsum (Vt s) k = Gv s (t + 101) + zsum df k := by
      intro k
      induction k with
      | zero =>
        intro _
        unfold Wv Gv
        rw [hdZsumZero, hdZsumZero, hdZsumZero]
        ring
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        obtain ⟨e1, e2⟩ := count23 s (t + 101) k hb (by omega) hn2
        have ed : df k = dlt k * pow2 (s + cpos (k + 1)) - Zs s k % pow2 (s + bpos k) := by
          rw [hdf]
        have d := Int.emod_add_mul_ediv (Wv s (t + 101) k) (pow2 (s + bpos k))
        rw [hdZsumSucc, hdZsumSucc, e2, ed, ← e1]
        omega
    have I := Id (t + 100) le_rfl
    have e : Wv s (t + 101) (t + 100) % pow2 N + zsum (Vt s) (t + 100) % pow2 N
        - Gv s (t + 101) - zsum df (t + 100) =
        (Wv s (t + 101) (t + 100) % pow2 N - Wv s (t + 101) (t + 100)) +
          (zsum (Vt s) (t + 100) % pow2 N - zsum (Vt s) (t + 100)) := by
      omega
    rw [e]
    exact dvd_add (hdDvdMod _ _) (hdDvdMod _ _)

theorem head72UV (s : ℤ) (t : ℕ) :
    originPt t → (rd t).h = .blank → head33 t →
      bounded (t + 101) → reaches (t + 101) (3752 * Lz t / 1000) →
      (t : ℤ) + 103 ≤ s →
      let L := Lz t
      let T := 224 * L / 100
      let U := Wv s (t + 101) (t + 100) % pow2 (s + T)
      let V := zsum (Vt s) (t + 100) % pow2 (s + T)
      ones U < Bn (t + 101) ∧ 1000 * ones V < 791 * L ∧
        ∃ d, |d| < pow2 (s + 81 * L / 100) ∧ pow2 (s + T) ∣ U + V - Gv s (t + 101) - d := by
  intro ho hblank h33 hb hreach hs L T U V
  have h36 := head72_36 s t ho hblank h33 hb hreach hs
  dsimp only at h36
  have hb6 := h36.2.2.1
  have a6 := hdAbs (10000 * bpos (t + 100) - 22500 * Lz t)
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hL := hdLpos t hbt ho.2.1
  have eT : T = 224 * Lz t / 100 := rfl
  have hT : 22400 * Lz t - 10000 < 10000 * T ∧ 10000 * T ≤ 22400 * Lz t := by omega
  have hTb : T ≤ bpos (t + 100) := by omega
  have hsT : 0 ≤ s + T := by omega
  have h33' : 100 * cpos (t + 100) ≤ 79 * Lz t := h33
  exact ⟨hdUVU s t T ho hb hs h33' hT hTb, hdUVV s t T ho hb hs h33' hsT,
    hdUVd s t (s + T) ho hblank h33 hb hs⟩

private theorem hdCarry (U V D N w : ℤ) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hU0 : 0 ≤ U) (hU : U < pow2 N) (hV0 : 0 ≤ V) (hV : V < pow2 N)
    (hbit : U / pow2 D % 2 = 1) (hw : (U + V) % pow2 N = w) (hlt : w < pow2 D) :
    N - D ≤ ones U + ones V := by
  have pD := hdPow2Pos hD
  have pN := hdPow2Pos (hD.trans hDN)
  have hm : 0 ≤ N - D := by omega
  have em : pow2 N = pow2 D * pow2 (N - D) := by
    rw [← hdPow2Add hD hm, add_sub_cancel]
  have hu0 : 0 ≤ U / pow2 D := Int.ediv_nonneg hU0 pD.le
  have hv0 : 0 ≤ V / pow2 D := Int.ediv_nonneg hV0 pD.le
  have Bw0 := Int.emod_nonneg (U + V) pN.ne'
  rw [hw] at Bw0
  have E : U + V = pow2 N + w := by
    have g := Int.emod_add_mul_ediv (U + V) (pow2 N)
    rw [hw] at g
    have q0 : 0 ≤ (U + V) / pow2 N := Int.ediv_nonneg (by omega) pN.le
    have q2 : (U + V) / pow2 N < 2 := Int.ediv_lt_of_lt_mul pN (by omega)
    have q1 : (U + V) / pow2 N ≠ 0 := by
      intro z
      rw [z, mul_zero, add_zero] at g
      have hUD : pow2 D ≤ U := by
        by_contra hc
        rw [Int.ediv_eq_zero_of_lt hU0 (by omega)] at hbit
        omega
      omega
    have q : (U + V) / pow2 N = 1 := by omega
    rw [q, mul_one] at g
    omega
  have DU := Int.emod_add_mul_ediv U (pow2 D)
  have DV := Int.emod_add_mul_ediv V (pow2 D)
  have BU0 := Int.emod_nonneg U pD.ne'
  have BU1 := Int.emod_lt_of_pos U pD
  have BV0 := Int.emod_nonneg V pD.ne'
  have BV1 := Int.emod_lt_of_pos V pD
  obtain ⟨c, hc⟩ : ∃ c, c = (U % pow2 D + V % pow2 D) / pow2 D := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Int.ediv_nonneg (by omega) pD.le
  have hc1 : c < 2 := hc ▸ Int.ediv_lt_of_lt_mul pD (by omega)
  have Sm : U / pow2 D + V / pow2 D + c = pow2 (N - D) := by
    have A : (U + V) / pow2 D = U / pow2 D + V / pow2 D + c := by
      have e : U + V = (U % pow2 D + V % pow2 D) + (U / pow2 D + V / pow2 D) * pow2 D := by
        rw [add_mul, mul_comm (U / pow2 D), mul_comm (V / pow2 D)]
        omega
      rw [e, Int.add_mul_ediv_right _ _ pD.ne', ← hc]
      ring
    rw [← A, E, em, add_comm, Int.add_mul_ediv_left _ _ pD.ne',
      Int.ediv_eq_zero_of_lt Bw0 hlt, zero_add]
  have Om := hdOnesPow2Sub hm
  have OU := hdOnesHigh hU0 hD
  have OV := hdOnesHigh hV0 hD
  suffices N - D ≤ ones (U / pow2 D) + ones (V / pow2 D) by omega
  generalize U / pow2 D = u at *
  generalize V / pow2 D = v at *
  rcases (show c = 0 ∨ c = 1 by omega) with C | C
  · have e : pow2 (N - D) - 1 = (u - 1) + v := by omega
    rw [e] at Om
    have A := hdOnesAdd (show 0 ≤ u - 1 by omega) hv0
    have k0 : 0 ≤ u / 2 := by omega
    have e1 : u = 2 * (u / 2) + 1 := by omega
    have e2 : u - 1 = 2 * (u / 2) := by omega
    have o1 : ones u = ones (u / 2) + 1 := by
      conv_lhs => rw [e1]
      exact hdOnesSucc k0
    have o2 : ones (u - 1) = ones (u / 2) := by
      rw [e2]
      exact hdOnesDouble k0
    omega
  · have e : pow2 (N - D) - 1 = u + v := by omega
    rw [e] at Om
    have := hdOnesAdd hu0 hv0
    omega

private theorem hdCarryEnd (s L T b W Z0 Sv G g d B y : ℤ) (hs0 : 0 ≤ s) (hL : 10 ^ 30 < L)
    (hB : B * 10 ^ 16 < L)
    (hT : 22400 * L - 10000 < 10000 * T ∧ 10000 * T ≤ 22400 * L)
    (hb6 : -(6 * L) < 10000 * b - 22500 * L ∧ 10000 * b - 22500 * L < 6 * L)
    (hy1 : 1248 * L < 1000 * y) (hy2 : 1000 * y < 1252 * L)
    (hU : ones (W % pow2 (s + T)) < B) (hV : 1000 * ones (Sv % pow2 (s + T)) < 791 * L)
    (hd : |d| < pow2 (s + 81 * L / 100))
    (hdiv : pow2 (s + T) ∣ W % pow2 (s + T) + Sv % pow2 (s + T) - G - d)
    (hg : pow2 (s + T) ∣ G - g) (hgb : |g| < pow2 (s + 1002 * L / 1000))
    (c23 : W % pow2 (s + b) = Z0 % pow2 (s + b))
    (hbit : zTestBit Z0 (s + y - 2) = true) : False := by
  have hbp : T ≤ b := by omega
  have hN : 0 ≤ s + T := by omega
  have PN := hdPow2Pos hN
  have hpos : 0 ≤ s + y - 2 := by omega
  obtain ⟨-, hbit⟩ := (hdZTest _ _).mp hbit
  have key : ∀ (x M : ℤ), s + y - 2 + 1 ≤ M →
      x % pow2 M / pow2 (s + y - 2) % 2 = x / pow2 (s + y - 2) % 2 := by
    intro x M hM
    have q := hdPow2Succ hpos
    have dv : pow2 (s + y - 2) * 2 ∣ pow2 M := by
      rw [mul_comm, ← q]
      exact hdPow2Dvd (by omega) hM
    have p := hdPow2Pos hpos
    have e1 := hdModMul (x % pow2 M) p.le
    have e2 := hdModMul x p.le
    rw [Int.emod_emod_of_dvd x dv] at e1
    have m1 : x % pow2 M % pow2 (s + y - 2) = x % pow2 (s + y - 2) :=
      Int.emod_emod_of_dvd x ((dvd_mul_right _ _).trans dv)
    rw [m1] at e1
    exact mul_left_cancel₀ p.ne' (by omega)
  have Ub : W % pow2 (s + T) / pow2 (s + y - 2) % 2 = 1 := by
    rw [key W (s + T) (by omega), ← key W (s + b) (by omega), c23, key Z0 (s + b) (by omega)]
    exact hbit
  have BU0 := Int.emod_nonneg W PN.ne'
  have BU1 := Int.emod_lt_of_pos W PN
  have BV0 := Int.emod_nonneg Sv PN.ne'
  have BV1 := Int.emod_lt_of_pos Sv PN
  clear c23 hbit key
  generalize W % pow2 (s + T) = U at *
  generalize Sv % pow2 (s + T) = V at *
  obtain ⟨E, hEdef⟩ : ∃ E, E = s + 1003 * L / 1000 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by omega
  have PE := hdPow2Mono (show E ≤ s + T by omega)
  have a1 := hdAbs d
  have a2 := hdAbs g
  have Bw : -pow2 E < g + d ∧ g + d < pow2 E := by
    have A := hdPow2Mono (show s + 81 * L / 100 ≤ s + 1002 * L / 1000 by omega)
    have C := hdPow2Mono (show s + 1002 * L / 1000 + 1 ≤ E by omega)
    rw [hdPow2Succ (by omega)] at C
    omega
  have Ew : (U + V) % pow2 (s + T) = (g + d) % pow2 (s + T) := by
    have D : pow2 (s + T) ∣ (U + V) - (g + d) := by
      have e : U + V - (g + d) = (U + V - G - d) + (G - g) := by ring
      rw [e]
      exact dvd_add hdiv hg
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd D)
  clear hdiv hg hd hgb a1 a2
  by_cases Neg : g + d < 0
  · have Ev : (g + d) % pow2 (s + T) = pow2 (s + T) + (g + d) := by
      rw [← Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hNE : 0 ≤ s + T - E := by omega
    have Pq := hdPow2Pos hNE
    have Sp : pow2 (s + T) + (g + d) = (pow2 E + (g + d)) + pow2 E * (pow2 (s + T - E) - 1) := by
      have e : pow2 (s + T) = pow2 E * pow2 (s + T - E) := by
        rw [← hdPow2Add hE0 hNE, add_sub_cancel]
      rw [e]
      ring
    have Om : ones ((U + V) % pow2 (s + T)) = ones (pow2 E + (g + d)) + (s + T - E) := by
      rw [Ew, Ev, Sp, hdOnesSplit hE0 (by omega) (by omega) (by omega), hdOnesPow2Sub hNE]
    have A := countPiAdd (s + T) U V
    rw [hdPi _ hN, hdPi _ hN, hdPi _ hN, Int.emod_eq_of_lt BU0 BU1,
      Int.emod_eq_of_lt BV0 BV1] at A
    have O0 := hdOnesNonneg (pow2 E + (g + d))
    omega
  · have Ev : (g + d) % pow2 (s + T) = g + d := Int.emod_eq_of_lt (by omega) (by omega)
    have Lt : g + d < pow2 (s + y - 2) := by
      have A := hdPow2Mono (show E ≤ s + y - 2 by omega)
      omega
    have C := hdCarry U V (s + y - 2) (s + T) (g + d) hpos (by omega) BU0 BU1 BV0 BV1 Ub
      (Ew.trans Ev) Lt
    omega

theorem head72Second (t : ℕ) :
    originPt t → (rd t).h = .blank → head33 t → bounded (t + 101) →
      stops (t + 101) 3752 1000 (Lz t) := by
  intro ho hblank h33 hb
  have hmt := ho.2.1
  apply hdStops _ _ _ _ (by norm_num)
  intro R
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have hL := hdLpos t hbt hmt
  have h29 := high29 t (t + 101) ho (by omega) (by omega) hb
  obtain ⟨s, hsdef⟩ : ∃ s, s = (t : ℤ) + 103 := ⟨_, rfl⟩
  have hs : (t : ℤ) + 103 ≤ s := by omega
  have hs0 : 0 ≤ s := by omega
  have hn2 : ((t + 101 : ℕ) : ℤ) + 2 ≤ s := by omega
  clear hsdef
  have h36 := head72_36 s t ho hblank h33 hb R hs
  dsimp only at h36
  obtain ⟨-, -, hb6, -, y, -, hy1, hy2, -, hbit⟩ := h36
  have huv := head72UV s t ho hblank h33 hb R hs
  dsimp only at huv
  obtain ⟨hU, hV, d, hd, hdiv⟩ := huv
  have hgm := head72GMod s t ho hblank hb hs
  dsimp only at hgm
  obtain ⟨g, hg, hgb⟩ := hgm
  have c23 := (count23 s (t + 101) (t + 100) hb (by omega) hn2).1
  have a6 := hdAbs (10000 * bpos (t + 100) - 22500 * Lz t)
  have hT : 22400 * Lz t - 10000 < 10000 * (224 * Lz t / 100) ∧
      10000 * (224 * Lz t / 100) ≤ 22400 * Lz t := by omega
  exact hdCarryEnd s (Lz t) (224 * Lz t / 100) (bpos (t + 100)) (Wv s (t + 101) (t + 100))
    (Zs s (t + 100)) (zsum (Vt s) (t + 100)) (Gv s (t + 101)) g d (Bn (t + 101)) y hs0 hL h29
    hT (by omega) hy1 hy2 hU hV hd hdiv hg hgb c23 hbit

theorem head72Next (t i' : ℕ) :
    originPt t → (rd t).h = .blank → head33 t → nextMain t i' → bounded (i' + 100) →
      head33 i' := by
  intro ho hblank h33 hn hb
  have hmt := ho.2.1
  have hi : i' = t + 1 ∨ i' = t + 2 := by
    rcases hn.2.2.2 with e | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hbi : bounded i' := hdBoundedLe hb (by omega)
  have hL' := high27Next t 0 i' (hdSZero ho) (by omega) hn hbi
  rw [show tL (0 + 1) = 2432 from rfl] at hL'
  have aL := hdAbs (512 * Lz i' - 2432 * Lz t)
  have hbt : bounded t := hdBoundedLe hbi (by omega)
  have hL := hdLpos t hbt hmt
  unfold head33
  rcases hi with rfl | rfl
  · have hb0 : bounded (t + 100) := hdBoundedLe hb (by omega)
    have c : 1000 * cpos (t + 100 + 1) < 3751 * Lz t :=
      hdStopsC (t + 100) 3751 1000 _ (by norm_num) (hdBoundedLe hb (by omega))
        (head72First t ho hblank h33 hb0)
    change 1000 * cpos (t + 1 + 100) < 3751 * Lz t at c
    omega
  · have hb1 : bounded (t + 101) := hdBoundedLe hb (by omega)
    have c : 1000 * cpos (t + 101 + 1) < 3752 * Lz t :=
      hdStopsC (t + 101) 3752 1000 _ (by norm_num) (hdBoundedLe hb (by omega))
        (head72Second t ho hblank h33 hb1)
    change 1000 * cpos (t + 2 + 100) < 3752 * Lz t at c
    omega

private theorem hdSSnoc {t z : ℕ} (hS : SRun t z) (h1 : reading (t + z) ≠ none)
    (h2 : isMain (t + z)) (h3 : (rd (t + z)).h = .S) : SRun t (z + 1) := by
  refine ⟨hS.1, fun k hk ↦ ?_⟩
  rcases eq_or_ne k z with rfl | hne
  · exact ⟨h1, h2, h3⟩
  · exact hS.2 k (by omega)

private theorem hdFst (a : ℕ) (m : Mark) : (a, m).1 = a := rfl

private theorem hdSnd (a : ℕ) (m : Mark) : (a, m).2 = m := rfl

private theorem hdRoundAux (j : ℕ) (h : (rd (j + 1)).aux = true) :
    roundInfo (j + 1) = roundInfo j := by
  rw [roundInfo]
  dsimp only
  rw [h]
  simp only [↓reduceIte]

private theorem hdRoundMain (j : ℕ) (h : isMain (j + 1)) :
    roundInfo (j + 1) =
      ((match (roundInfo j).2 with | .S => (roundInfo j).1 + 1 | _ => 0), (rd (j + 1)).h) := by
  unfold isMain at h
  rw [roundInfo]
  dsimp only
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem hdRoundSnd (j : ℕ) (h : isMain j) : (roundInfo j).2 = (rd j).h := by
  cases j with
  | zero => rw [roundInfo.eq_1, hdSnd]
  | succ k => rw [hdRoundMain k h]

private theorem hdZcSucc (j : ℕ) (hj : isMain j) (hsj : isMain (j + 1)) :
    zc (j + 1) = match (rd j).h with | .S => zc j + 1 | _ => 0 := by
  unfold zc
  rw [hdRoundMain j hsj, hdRoundSnd j hj]

private theorem hdZcSucc2 (k : ℕ) (hk : isMain k) (ha : (rd (k + 1)).aux = true)
    (hm : isMain (k + 2)) (hb : (rd k).h = .blank) : zc (k + 2) = 0 := by
  unfold zc
  rw [hdRoundMain (k + 1) hm, hdRoundAux k ha, hdRoundSnd k hk, hb]

private theorem hdGroup (m : ℕ) : reading m ≠ none → isMain m →
    ∃ t0, m = t0 + zc m ∧ SRun t0 (zc m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h hm
    cases m with
    | zero =>
      have e : zc 0 = 0 := by
        unfold zc
        rw [roundInfo.eq_1, hdFst]
      rw [e]
      exact ⟨0, rfl, hdSZero ⟨h, hm, e⟩⟩
    | succ j =>
      have hj : reading j ≠ none := hdSomeLe h (by omega)
      cases ha : (rd j).aux with
      | true =>
        obtain ⟨k, rfl, hb, hk, -⟩ := hdAux j hj ha
        have e : zc (k + 1 + 1) = 0 := hdZcSucc2 k hk ha hm hb
        rw [e]
        exact ⟨k + 1 + 1, rfl, hdSZero ⟨h, hm, e⟩⟩
      | false =>
        have hjm : isMain j := ha
        have e := hdZcSucc j hjm hm
        cases hh : (rd j).h with
        | S =>
          rw [hh] at e
          dsimp only at e
          obtain ⟨t0, et, hS⟩ := ih j (by omega) hj hjm
          rw [e]
          refine ⟨t0, congrArg (· + 1) et, hdSSnoc hS ?_ ?_ ?_⟩ <;> rw [← et] <;> assumption
        | blank =>
          rw [hh] at e
          dsimp only at e
          rw [e]
          exact ⟨j + 1, rfl, hdSZero ⟨h, hm, e⟩⟩
        | H =>
          rw [hh] at e
          dsimp only at e
          rw [e]
          exact ⟨j + 1, rfl, hdSZero ⟨h, hm, e⟩⟩

private theorem hdPrevOrigin (t : ℕ) (ho : originPt t) (ht : t ≠ 0) :
    ∃ p, p < t ∧ nextMain p t ∧ (rd p).h = .blank := by
  obtain ⟨h, hm, hz⟩ := ho
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hj : reading j ≠ none := hdSomeLe h (by omega)
  cases ha : (rd j).aux with
  | true =>
    obtain ⟨k, rfl, hb, hk, -⟩ := hdAux j hj ha
    exact ⟨k, by omega, ⟨hk, hm, h, Or.inr ⟨rfl, ha⟩⟩, hb⟩
  | false =>
    have hjm : isMain j := ha
    have e := hdZcSucc j hjm hm
    refine ⟨j, by omega, ⟨hjm, hm, h, Or.inl rfl⟩, ?_⟩
    rcases hdMainMark j hj hjm with hs | hs
    · rw [hs] at e
      dsimp only at e
      exact absurd (e.symm.trans hz) (Nat.succ_ne_zero _)
    · exact hs

theorem headInit : bounded 100 ∧ cpos 100 = 104 ∧ head33 0 := by
  have ec : cpos 100 = 104 := by
    unfold cpos
    rw [initC100, Option.getD_some]
  refine ⟨fun i hi ↦ ?_, ec, ?_⟩
  · obtain ⟨w, w', r, e, -, er, hlt⟩ := initReadings i hi
    refine ⟨w, r, e, er, ?_⟩
    have hri : reading i ≠ none := by
      rw [e]
      exact Option.some_ne_none _
    have g := hdMle hri (Nat.zero_le i)
    have ew : Mz i = w.M := by
      have h : rd i = w := by
        unfold rd
        rw [e, Option.getD_some]
      rw [hdMzEq, h]
    rw [ew] at g
    have m0 := hdM0
    generalize Mz 0 = M at *
    omega
  · have eL : Lz 0 = L0 := by
      rw [hdLzEq]
      exact hdReading0.2.2.2.1
    unfold head33
    rw [Nat.zero_add, ec, eL]
    unfold L0
    omega

theorem head33OfOriginPt (t : ℕ) : originPt t → bounded (t + 100) → head33 t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ho hb
    by_cases ht : t = 0
    · rw [ht]
      exact headInit.2.2
    obtain ⟨p, hp, hn, hblank⟩ := hdPrevOrigin t ho ht
    have hpm := hn.1
    have hrp : reading p ≠ none := hdSomeLe ho.1 (by omega)
    obtain ⟨t0, et, hS⟩ := hdGroup p hrp hpm
    generalize zc p = m at *
    have h0 : head33 t0 := ih t0 (by omega) hS.1 (hdBoundedLe hb (by omega))
    rw [et] at hn hblank
    by_cases hm : 6 ≤ m
    · exact head71LongNext t0 m t hS hm hblank hn h0 hb
    by_cases e : m = 0
    · rw [e, Nat.add_zero] at hn hblank
      exact head72Next t0 t hS.1 hblank h0 hn hb
    · exact head71Short t0 m t hS (by omega) (by omega) hblank hn h0 hb

private theorem hdStop50 {i : ℕ} {num den L : ℤ} (h : stops i num den L) (hd : 0 < den)
    (hn : num ≤ 50 * den) (hL : 0 ≤ L) : ∃ b, posB i = some b ∧ b < 50 * L := by
  obtain ⟨b, e, h⟩ := h
  refine ⟨b, e, lt_of_mul_lt_mul_left ?_ hd.le⟩
  have m : num * L ≤ 50 * den * L := mul_le_mul_of_nonneg_right hn hL
  have e' : den * (50 * L) = 50 * den * L := by ring
  omega

theorem headUnit (n : ℕ) :
    bounded n → 100 ≤ n →
      ∃ t b, isMain t ∧ t + 100 ≤ n ∧ posB n = some b ∧ b < 50 * Lz t := by
  intro hb hn
  have hp : ∃ p d, d ≤ 1 ∧ n = p + 100 + d ∧ isMain p ∧ reading p ≠ none ∧
      (d = 1 → (rd p).h = .blank) := by
    have hr0 : reading (n - 100) ≠ none := hdReal hb (by omega)
    cases ha : (rd (n - 100)).aux with
    | true =>
      obtain ⟨k, ek, hbl, hm, -⟩ := hdAux _ hr0 ha
      exact ⟨k, 1, le_rfl, by omega, hm, hdSomeLe hr0 (by omega), fun _ ↦ hbl⟩
    | false => exact ⟨n - 100, 0, by omega, by omega, ha, hr0, fun h ↦ absurd h (by omega)⟩
  obtain ⟨p, d, hd, en, hpm, hrp, hdb⟩ := hp
  obtain ⟨t0, et, hS⟩ := hdGroup p hrp hpm
  generalize zc p = z at *
  have ho := hS.1
  have hm0 := ho.2.1
  have hb0 : bounded (t0 + 100) := hdBoundedLe hb (by omega)
  have hbt : bounded t0 := hdBoundedLe hb (by omega)
  have h33 := head33OfOriginPt t0 ho hb0
  have hL0 := hdLpos t0 hbt hm0
  have Fin : ∀ u : ℕ, ∀ num den : ℤ, isMain u → bounded u → u + 100 ≤ n →
      stops n num den (Lz u) → 0 < den → num ≤ 50 * den →
      ∃ t b, isMain t ∧ t + 100 ≤ n ∧ posB n = some b ∧ b < 50 * Lz t := by
    intro u num den hu hbu hun hs hden hnum
    have hLu := hdLpos u hbu hu
    obtain ⟨b, e, hlt⟩ := hdStop50 hs hden hnum (by omega)
    exact ⟨u, b, hu, hun, e, hlt⟩
  by_cases hz : 6 ≤ z
  · have hbp : bounded p := hdBoundedLe hb (by omega)
    rw [et] at hpm hbp hdb
    by_cases e : d = 0
    · have en' : n = t0 + z + 100 := by omega
      refine Fin (t0 + z) 1 1 hpm hbp (by omega) ?_ (by norm_num) (by norm_num)
      rw [en']
      exact head71LongRead t0 z hS hz h33 (en' ▸ hb)
    · have en' : n = t0 + z + 101 := by omega
      have hbl : (rd (t0 + z)).h = .blank := hdb (by omega)
      obtain ⟨b, eb, hlt⟩ := head71LongSecond t0 z hS hz hbl h33 (en' ▸ hb)
      have k2 := (high28 t0 z hS hz hbp).2.1
      have hLp := hdLpos _ hbp hpm
      refine ⟨t0 + z, b, hpm, by omega, ?_, by omega⟩
      rw [en']
      exact eb
  have Go : ∀ k : ℕ, ∀ num den : ℤ, n = t0 + k → 100 ≤ k → stops (t0 + k) num den (Lz t0) →
      0 < den → num ≤ 50 * den →
      ∃ t b, isMain t ∧ t + 100 ≤ n ∧ posB n = some b ∧ b < 50 * Lz t := by
    intro k num den ek hk hs hden hnum
    exact Fin t0 num den hm0 hbt (by omega) (ek ▸ hs) hden hnum
  have Bk : ∀ k : ℕ, n = t0 + k → bounded (t0 + k) := fun k ek ↦ ek ▸ hb
  have HSz : ∀ k : ℕ, k ≤ z → SRun t0 k := fun k hk ↦ hdSLe hS hk
  have hz6 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
  have hd2 : d = 0 ∨ d = 1 := by omega
  rcases hz6 with e | e | e | e | e | e <;> rcases hd2 with f | f
  · have ek : n = t0 + 100 := by omega
    have ep : p = t0 := by omega
    rcases hdMainMark p hrp hpm with hs | hs <;> rw [ep] at hs hrp
    · have hS1 : SRun t0 1 := hdSSnoc (hdSZero ho) hrp hm0 hs
      exact Go 100 224 100 ek le_rfl (headA1 t0 hS1 h33 (Bk _ ek)) (by norm_num) (by norm_num)
    · exact Go 100 3751 1000 ek le_rfl (head72First t0 ho hs h33 (Bk _ ek)) (by norm_num)
        (by norm_num)
  · have ek : n = t0 + 101 := by omega
    have ep : p = t0 := by omega
    have hs : (rd t0).h = .blank := ep ▸ hdb f
    exact Go 101 3752 1000 ek (by norm_num) (head72Second t0 ho hs h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 101 := by omega
    exact Go 101 224 100 ek (by norm_num) (headA2 t0 (HSz 1 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 102 := by omega
    exact Go 102 48 10 ek (by norm_num) (headA3 t0 (HSz 1 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 102 := by omega
    exact Go 102 48 10 ek (by norm_num) (headA3 t0 (HSz 1 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 103 := by omega
    exact Go 103 725 100 ek (by norm_num) (headA4 t0 (HSz 2 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 103 := by omega
    exact Go 103 725 100 ek (by norm_num) (headA4 t0 (HSz 2 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 104 := by omega
    exact Go 104 99 10 ek (by norm_num) (headA5 t0 (HSz 3 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 104 := by omega
    exact Go 104 99 10 ek (by norm_num) (headA5 t0 (HSz 3 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 105 := by omega
    exact Go 105 28 1 ek (by norm_num) (headA6 t0 (HSz 4 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 105 := by omega
    exact Go 105 28 1 ek (by norm_num) (headA6 t0 (HSz 4 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)
  · have ek : n = t0 + 106 := by omega
    exact Go 106 46 1 ek (by norm_num) (headA7 t0 (HSz 5 (by omega)) h33 (Bk _ ek))
      (by norm_num) (by norm_num)

private theorem hdStepArith (Mt Mn Lt Kt c r b P n : ℤ) (M1 : 10 ^ 31 < Mt)
    (E : Lt = Mt - Kt) (hK : 1 ≤ Kt) (eb : b = c + r) (hlt : b < 50 * Lt) (hc : -n ≤ c)
    (hP : 2 ^ 100 ≤ P) (A : P * Mt ≤ 10 * Mn) (B : n * 10 ^ 31 ≤ 10 * Mn) :
    r * 10 ^ 12 ≤ Mn := by
  have A' : 2 ^ 100 * Mt ≤ 10 * Mn := (mul_le_mul_of_nonneg_right hP (by omega)).trans A
  omega

theorem headStep (n : ℕ) : bounded n → 100 ≤ n → lengthOk n := by
  intro hb hn
  obtain ⟨t, b, hm, htn, eb, hlt⟩ := headUnit n hb hn
  have hrn : reading n ≠ none := lenReal _ hb
  obtain ⟨ebb, er⟩ := hdPosBSome hrn eb
  refine ⟨rd n, rlen n, hdRd hrn, er, ?_⟩
  rw [← hdMzEq]
  have hbt : bounded t := hdBoundedLe hb (by omega)
  have etn : t + (n - t) = n := by omega
  have A := len21 t (n - t) (by rw [etn]; exact hb)
  rw [etn] at A
  have B := len21 0 n (by rw [Nat.zero_add]; exact hb)
  rw [Nat.zero_add] at B
  have B' : (n : ℤ) * 10 ^ 31 ≤ 10 * Mz n := by
    have m0 := hdM0
    have p : (n : ℤ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    exact (mul_le_mul p m0.le (by norm_num) (by positivity)).trans B
  have C := hdCposLow n hrn
  have M := hdL t hbt hm
  have P100 : (2 : ℤ) ^ 100 ≤ 2 ^ (n - t) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact hdStepArith (Mz t) (Mz n) (Lz t) (Kz t) (cpos n) (rlen n) b (2 ^ (n - t)) n M.1
    M.2.2.2.2 (hdK (rd t)) ebb hlt C P100 A B'

theorem headAll (n : ℕ) : lengthOk n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : 100 ≤ n
    · exact headStep n ih h
    · exact headInit.1 n (by omega)

theorem w28Readings (n : ℕ) : readingFromFirst n ≠ none := by
  intro h
  obtain ⟨z, r, e, -⟩ := headAll n
  rw [hdReadingDef, Nat.add_comm, hdFromFirst h origin] at e
  exact Option.some_ne_none _ e.symm

end BusyBeaver.BB6.W28
