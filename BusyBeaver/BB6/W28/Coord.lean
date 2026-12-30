module

public import BusyBeaver.BB6.W28.Init
public import Mathlib.Data.Int.Bitwise
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace BusyBeaver.BB6.W28

def zTestBit (x n : ℤ) : Bool := if 0 ≤ n then x.testBit n.toNat else false

def readSegs (z : ReadingStart) : List Segment :=
  match parse z.A with
  | some (l, _) => l
  | none => []

def rdQ (z : ReadingStart) : ℤ := segLen (readSegs z)

def rdD (z : ReadingStart) : ℤ := readD z.M (readSegs z)

def rdE (z : ReadingStart) : ℤ := readE (readSegs z)

def rdEta (z : ReadingStart) : ℤ := segEta (readSegs z)

def rdL (z : ReadingStart) : ℤ := z.p - rdQ z

def topPlus (z z' : ReadingStart) : ℤ :=
  match z.h with
  | .blank =>
    if z'.aux then pow2 (rdD z - 1) - (if rdE z % 2 = 0 then pow2 z'.p else 0)
    else pow2 (rdD z + 1)
  | _ => pow2 (rdD z + 1)

def topMinus (z : ReadingStart) : ℤ :=
  match z.h with
  | .S => 12 * pow2 (rdL z)
  | .H => 4 * pow2 (rdL z)
  | .blank => 0

def retBigT (z z' : ReadingStart) : ℤ := topPlus z z' - topMinus z

def retDelta (z z' : ReadingStart) : ℤ :=
  match z.h with
  | .blank => if z'.aux then 1 - (rdEta z + 1) / 2 else 1
  | _ => 5 - 2 * rdEta z

def segWeight (base c : ℤ) : List Segment → ℤ
  | [] => 0
  | s :: t =>
    (pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: t) / 2) + segWeight base 1 t

def segHead (base c : ℤ) : List Segment → ℤ
  | [] => 0
  | s :: t => (pow2 (segK s + 2) - c) * pow2 (base + 3 * segLen (s :: t) / 2)

def vsegs (z : ReadingStart) : List Segment :=
  if z.aux then readSegs z else (readSegs z).tail

def vc (z : ReadingStart) : ℤ := if z.aux then 3 else 1

def segWidths : List Segment → ℤ
  | [] => 0
  | s :: t => segK s + 2 + segWidths t

def segOverlap (base t : ℤ) : List Segment → ℤ
  | [] => 0
  | s :: rest =>
    let P := base + 3 * segLen (s :: rest) / 2
    max 0 (min (P + segK s + 2) t - P) + segOverlap base t rest

def rd (i : ℕ) : ReadingStart := (reading i).getD firstStart

def cpos (i : ℕ) : ℤ := (posC i).getD 0

def rlen (i : ℕ) : ℤ := (stR (rd i)).getD 0

def bpos (i : ℕ) : ℤ := cpos i + rlen i

def Zs (s : ℤ) (i : ℕ) : ℤ := pow2 (s + cpos i) * stX (rd i)

def dlt (i : ℕ) : ℤ := retDelta (rd i) (rd (i + 1))

def Tplus (s : ℤ) (i : ℕ) : ℤ := topPlus (rd i) (rd (i + 1)) * pow2 (s + cpos (i + 1))

def Tminus (s : ℤ) (i : ℕ) : ℤ := topMinus (rd i) * pow2 (s + cpos (i + 1))

def headTerm (s : ℤ) (i : ℕ) : ℤ :=
  if (rd i).aux then 0 else segHead (s + bpos i - 1) 3 (readSegs (rd i))

def Gstar (s : ℤ) (i : ℕ) : ℤ := Tplus s i - Tminus s i - headTerm s i

def Vt (s : ℤ) (i : ℕ) : ℤ := segWeight (s + bpos i - 1) (vc (rd i)) (vsegs (rd i))

private lemma pow2_eq {n : ℤ} (h : 0 ≤ n) : pow2 n = 2 ^ n.toNat := ite_eq_left h

private lemma pow2_nonneg (n : ℤ) : 0 ≤ pow2 n := by
  unfold pow2
  split <;> positivity

private lemma pow2_pos {n : ℤ} (h : 0 ≤ n) : 0 < pow2 n := by
  rw [pow2_eq h]
  positivity

private lemma pow2_add {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pow2 (a + b) = pow2 a * pow2 b := by
  rw [pow2_eq ha, pow2_eq hb, pow2_eq (by omega : 0 ≤ a + b), Int.toNat_add ha hb, pow_add]

private lemma pow2_natCast (n : ℕ) : pow2 n = ((2 ^ n : ℕ) : ℤ) := by
  rw [pow2_eq (Int.natCast_nonneg n), Int.toNat_natCast]
  push_cast
  rfl

private lemma segLen_cons (s : Segment) (t : List Segment) :
    segLen (s :: t) = s.1 + segLen t := by
  simp [segLen]

private lemma segLen_append (l₁ l₂ : List Segment) :
    segLen (l₁ ++ l₂) = segLen l₁ + segLen l₂ := by
  simp [segLen]

private def segsEven (l : List Segment) : Prop := ∀ s ∈ l, 2 ≤ s.1 ∧ s.1 % 2 = 0

private lemma segsEven_cons {s : Segment} {t : List Segment} :
    segsEven (s :: t) ↔ (2 ≤ s.1 ∧ s.1 % 2 = 0) ∧ segsEven t := by
  simp [segsEven]

private lemma segsEven_append {l₁ l₂ : List Segment} :
    segsEven (l₁ ++ l₂) ↔ segsEven l₁ ∧ segsEven l₂ := by
  simp only [segsEven, List.mem_append]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (.inl hs), fun s hs ↦ h s (.inr hs)⟩,
    fun h s hs ↦ hs.elim (h.1 s) (h.2 s)⟩

private lemma segsEven_len {l : List Segment} (h : segsEven l) :
    0 ≤ segLen l ∧ segLen l % 2 = 0 := by
  induction l with
  | nil => simp [segLen]
  | cons s t ih =>
    rw [segsEven_cons] at h
    have := ih h.2
    rw [segLen_cons]
    omega

private lemma segsEven_cons_len {s : Segment} {t : List Segment} (h : segsEven (s :: t)) :
    2 ≤ segLen (s :: t) := by
  rw [segsEven_cons] at h
  have := segsEven_len h.2
  rw [segLen_cons]
  omega

private lemma segK_bounds (s : Segment) : s.1 - 1 ≤ segK s ∧ segK s ≤ s.1 := by
  obtain ⟨d, q⟩ := s
  cases q <;> simp only [segK] <;> omega

private lemma nu2_natCast (n : ℕ) : nu2 n = padicValNat 2 n := by
  simp [nu2]

private lemma padicValNat_two_odd {n : ℕ} (h : n % 2 = 1) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

private lemma padicValNat_two_double {n : ℕ} (h : n ≠ 0) :
    padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
  rw [padicValNat.mul two_ne_zero h, padicValNat_self, add_comm]

private lemma parsePos_spec (n : ℕ) :
    ∀ (z : ℕ) (l : List Segment) (u : ℤ), z % 2 = 0 → parsePos n z = some (l, u) →
      ∃ d s t, l = (d, s) :: t ∧ segsEven l ∧ (segEta l = 1 ∨ segEta l = 4) ∧
        (t ≠ [] → s = .one) ∧ (padicValNat 2 n : ℤ) + z = segK (d, s) - 1 ∧
        ((n * 2 ^ z / 2 ^ (segLen l).toNat : ℕ) : ℤ) = u ∧
        ∀ pre sg post, l = pre ++ sg :: post → pre ≠ [] →
          (n * 2 ^ z).testBit (segLen pre - 2).toNat = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z l u hz h
    rw [parsePos] at h
    split_ifs at h with h0 h4 h1 h2
    · have hn : n = 2 * (2 * (n / 4)) := by omega
      have hm : n / 4 ≠ 0 := by omega
      obtain ⟨d, s, t, hl, hse, heta, hs, hnu, hu, hbit⟩ :=
        ih (n / 4) (by omega) (z + 2) l u (by omega) (by exact_mod_cast h)
      have hmul : n * 2 ^ z = n / 4 * 2 ^ (z + 2) := by
        conv_lhs => rw [hn]
        ring
      have hval : padicValNat 2 n = padicValNat 2 (n / 4) + 2 := by
        conv_lhs => rw [hn]
        rw [padicValNat_two_double (by omega), padicValNat_two_double hm]
      rw [hmul]
      refine ⟨d, s, t, hl, hse, heta, hs, ?_, hu, hbit⟩
      rw [hval]
      omega
    · obtain ⟨⟨l', u'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨d, s, t, hl, hse, heta, -, -, hu, hbit⟩ :=
        ih (n / 4) (by omega) 0 l' u' rfl (by exact_mod_cast hr)
      simp only [pow_zero, mul_one] at hu hbit
      have hlen := segsEven_len hse
      have hse' : segsEven (((z : ℤ) + 2, QDigit.one) :: l') := by
        rw [segsEven_cons]
        exact ⟨⟨by omega, by omega⟩, hse⟩
      refine ⟨_, _, l', rfl, hse', ?_, fun _ ↦ rfl, ?_, ?_, ?_⟩
      · rw [hl] at heta ⊢
        exact heta
      · rw [padicValNat_two_odd (by omega)]
        simp only [segK]
        omega
      · have e : (segLen (((z : ℤ) + 2, QDigit.one) :: l')).toNat
            = (z + 2) + (segLen l').toNat := by
          rw [segLen_cons]
          dsimp only
          omega
        rw [e, pow_add, ← Nat.div_div_eq_div_mul, pow_add, mul_comm n (2 ^ z),
          Nat.mul_div_mul_left _ _ (Nat.two_pow_pos z)]
        exact hu
      · intro pre sg post he hpre
        obtain _ | ⟨a, pre'⟩ := pre
        · exact absurd rfl hpre
        rw [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        have hp' : segsEven pre' := by
          rw [he, segsEven_append] at hse
          exact hse.1
        have hp0 := segsEven_len hp'
        have e : (segLen ((((z : ℤ) + 2, QDigit.one)) :: pre') - 2).toNat
            = (segLen pre').toNat + z := by
          rw [segLen_cons]
          dsimp only
          omega
        rw [e, Nat.testBit_mul_two_pow]
        simp only [le_add_iff_nonneg_left, zero_le, decide_true, Nat.add_sub_cancel,
          Bool.true_and]
        obtain _ | ⟨b, pre''⟩ := pre'
        · simp only [segLen, List.map_nil, List.sum_nil, Int.toNat_zero, Nat.testBit_zero,
            decide_eq_true_eq]
          omega
        · have h2 := segsEven_cons_len hp'
          have e2 : (segLen (b :: pre'')).toNat = (segLen (b :: pre'') - 2).toNat + 2 := by
            omega
          rw [e2, ← Nat.testBit_div_two_pow]
          exact hbit _ sg post he (List.cons_ne_nil _ _)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hn : n = 2 * (2 * (n / 4) + 1) := by omega
      have e : (segLen [((z : ℤ) + 2, QDigit.two)]).toNat = z + 2 := by
        simp only [segLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      refine ⟨_, _, [], rfl, ?_, .inl rfl, by simp, ?_, ?_, ?_⟩
      · rw [segsEven_cons]
        exact ⟨⟨by omega, by omega⟩, by simp [segsEven]⟩
      · have hval : padicValNat 2 n = 1 := by
          conv_lhs => rw [hn]
          rw [padicValNat_two_double (by omega), padicValNat_two_odd (by omega)]
        rw [hval]
        simp only [segK]
        omega
      · rw [e, pow_add, mul_comm n (2 ^ z), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos z)]
        rfl
      · intro pre sg post he hpre
        obtain _ | ⟨a, _ | ⟨b, pre⟩⟩ := pre <;> simp at he hpre
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : (segLen [((z : ℤ) + 2, QDigit.three)]).toNat = z + 2 := by
        simp only [segLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      refine ⟨_, _, [], rfl, ?_, .inr rfl, by simp, ?_, ?_, ?_⟩
      · rw [segsEven_cons]
        exact ⟨⟨by omega, by omega⟩, by simp [segsEven]⟩
      · rw [padicValNat_two_odd (by omega)]
        simp only [segK]
        omega
      · rw [e, pow_add, mul_comm n (2 ^ z), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos z)]
        rfl
      · intro pre sg post he hpre
        obtain _ | ⟨a, _ | ⟨b, pre⟩⟩ := pre <;> simp at he hpre

private lemma parse_spec {a u : ℤ} {l : List Segment} (h : parse a = some (l, u)) :
    0 < a ∧ ∃ d s t, l = (d, s) :: t ∧ segsEven l ∧ (segEta l = 1 ∨ segEta l = 4) ∧
      (t ≠ [] → s = .one) ∧ nu2 a = segK (d, s) - 1 ∧ a / pow2 (segLen l) = u ∧
      ∀ pre sg post, l = pre ++ sg :: post → pre ≠ [] →
        zTestBit a (segLen pre - 2) = true := by
  unfold parse at h
  have ha : 0 < a := by
    by_contra hc
    rw [Int.toNat_of_nonpos (by omega), parsePos, ite_eq_left rfl] at h
    exact Option.some_ne_none _ h.symm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  rw [Int.toNat_natCast] at h
  obtain ⟨d, s, t, hl, hse, heta, hs, hnu, hu, hbit⟩ :=
    parsePos_spec n 0 l u rfl (by exact_mod_cast h)
  simp only [pow_zero, mul_one, Nat.cast_zero, add_zero] at hnu hu hbit
  refine ⟨ha, d, s, t, hl, hse, heta, hs, ?_, ?_, ?_⟩
  · rw [nu2_natCast]
    exact hnu
  · rw [pow2_eq (segsEven_len hse).1, ← hu]
    push_cast
    rfl
  · intro pre sg post he hpre
    have h2 : 2 ≤ segLen pre := by
      rw [he, segsEven_append] at hse
      obtain _ | ⟨b, pre'⟩ := pre
      · exact absurd rfl hpre
      · exact segsEven_cons_len hse.1
    rw [zTestBit, ite_eq_left (by omega)]
    exact hbit pre sg post he hpre

private lemma parse_bounds {a u : ℤ} {l : List Segment} (h : parse a = some (l, u)) :
    segsEven l ∧ 2 ≤ segLen l ∧ nu2 a < segLen l := by
  obtain ⟨-, d, s, t, hl, hse, -, -, hnu, -⟩ := parse_spec h
  subst hl
  have ht := segsEven_len (segsEven_cons.1 hse).2
  refine ⟨hse, segsEven_cons_len hse, ?_⟩
  have := (segK_bounds (d, s)).2
  rw [hnu, segLen_cons]
  dsimp only at this ⊢
  omega

private lemma nu2_dec {a : ℤ} (ha : 0 < a) :
    0 ≤ nu2 a ∧ ∃ o : ℤ, o % 2 = 1 ∧ 0 < o ∧ a = pow2 (nu2 a) * o := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  have hn : n ≠ 0 := by omega
  rw [nu2_natCast]
  obtain ⟨o, ho⟩ : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hodd : o % 2 = 1 := by
    by_contra hc
    obtain ⟨c, hc⟩ : 2 ∣ o := by omega
    refine pow_succ_padicValNat_not_dvd (p := 2) hn ⟨c, ?_⟩
    conv_lhs => rw [ho, hc]
    ring
  refine ⟨Int.natCast_nonneg _, o, by omega, by omega, ?_⟩
  rw [pow2_natCast]
  exact_mod_cast ho

private lemma nu2_shift {k o : ℤ} (hk : 0 ≤ k) (ho : 0 < o) (hodd : o % 2 = 1) :
    nu2 (pow2 k * o) = k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ho.le
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [pow2_natCast, ← Nat.cast_mul, nu2_natCast,
    padicValNat.mul (pow_ne_zero _ two_ne_zero) (by omega), padicValNat.prime_pow,
    padicValNat_two_odd (by omega), add_zero]

private lemma read_inv {z : ReadingStart} {o : ReadResult} (h : read z = some o) :
    ∃ l u, parse z.A = some (l, u) ∧ o = ⟨segLen l, u, readD z.M l, readE l⟩ ∧
      segLen l < z.p := by
  unfold read at h
  split at h
  next l u hp =>
    dsimp only at h
    split_ifs at h with hc
    exact ⟨l, u, hp, (Option.some.inj h).symm, hc.2.1⟩
  next => exact absurd h.symm (Option.some_ne_none _)

private lemma next_inv {z z' : ReadingStart} (h : next z = some z') :
    ∃ l u, startOk z = true ∧ read z = some ⟨segLen l, u, readD z.M l, readE l⟩ ∧
      parse z.A = some (l, u) ∧ segLen l < z.p ∧
      nextRaw z ⟨segLen l, u, readD z.M l, readE l⟩ = some z' := by
  unfold next at h
  split_ifs at h with hok
  obtain ⟨o, hr, hn⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, u, hp, rfl, hq⟩ := read_inv hr
  exact ⟨l, u, hok, hr, hp, hq, (Option.filter_eq_some_iff.1 hn).1⟩

private lemma readSegs_parse {z : ReadingStart} {l : List Segment} {u : ℤ}
    (h : parse z.A = some (l, u)) : readSegs z = l := by
  simp only [readSegs, h]

private lemma stR_parse {z : ReadingStart} {l : List Segment} {u : ℤ}
    (h : parse z.A = some (l, u)) :
    stR z = some (if z.aux then segLen l else segLen l - nu2 z.A) := by
  simp only [stR, stQ, h, Option.map_some, stK, Option.some.injEq]
  split <;> omega

private lemma stX_plain {z : ReadingStart} (h : z.aux = false) :
    stX z = z.A / pow2 (nu2 z.A) := by
  simp [stX, h, stK]

private lemma segSum_even {l : List Segment} (h : segsEven l) (c : ℤ) : segSum c l % 2 = 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons s t ih =>
    have h2 := segsEven_cons_len h
    have hp : pow2 (3 * segLen (s :: t) / 2) % 2 = 0 := by
      have e : (3 * segLen (s :: t) / 2) = 1 + (3 * segLen (s :: t) / 2 - 1) := by omega
      rw [e, pow2_add (by omega) (by omega), show pow2 1 = 2 from rfl]
      omega
    rw [segSum, Int.add_emod, Int.mul_emod, hp, ih (segsEven_cons.1 h).2]
    simp

private lemma segWeight_sum {base : ℤ} (hb : 0 ≤ base) {l : List Segment} (h : segsEven l)
    (c : ℤ) : segWeight base c l = segSum c l * pow2 base := by
  induction l generalizing c with
  | nil => simp [segWeight, segSum]
  | cons s t ih =>
    have h0 := segsEven_len h
    rw [segWeight, segSum, ih (segsEven_cons.1 h).2,
      pow2_add hb (by omega : 0 ≤ 3 * segLen (s :: t) / 2)]
    ring

private lemma reading_succ (i : ℕ) : reading (i + 1) = (reading i).bind next := rfl

private lemma rd_reading {i : ℕ} {z : ReadingStart} (h : reading i = some z) : rd i = z := by
  simp [rd, h]

private lemma ret_inv {d v a : ℤ} {z' : ReadingStart} (h : ret d v a = some z') :
    z'.aux = false ∧ stX z' = pow2 (d + 1) - 2 * v + 1 := by
  unfold ret at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  obtain ⟨hv, hvd, hJ, -, hA, -⟩ := hc
  refine ⟨rfl, ?_⟩
  have hd : 0 ≤ d := by
    by_contra hn
    rw [pow2, ite_eq_right hn] at hvd
    omega
  have hA' : (retStart d v a).A = pow2 (retJ a - 1) * (pow2 (d + 1) - 2 * v + 1) := rfl
  have hpow : 0 < pow2 (retJ a - 1) := pow2_pos (by omega)
  rw [hA'] at hA
  have ho : 0 < pow2 (d + 1) - 2 * v + 1 := pos_of_mul_pos_right hA hpow.le
  have hodd : (pow2 (d + 1) - 2 * v + 1) % 2 = 1 := by
    rw [pow2_add hd zero_le_one, show pow2 1 = 2 from rfl]
    omega
  rw [stX_plain (show (retStart d v a).aux = false from rfl), hA',
    nu2_shift (by omega) ho hodd, Int.mul_ediv_cancel_left _ hpow.ne']

private lemma segWidths_le {l : List Segment} (h : segsEven l) :
    segWidths l ≤ segLen l + 2 * l.length := by
  induction l with
  | nil => simp [segWidths, segLen]
  | cons s t ih =>
    have := ih (segsEven_cons.1 h).2
    have := (segK_bounds s).2
    rw [segWidths, segLen_cons, List.length_cons]
    omega

private lemma segOverlap_widths (base t : ℤ) {l : List Segment} (h : segsEven l) :
    segOverlap base t l ≤ segWidths l := by
  induction l with
  | nil => simp [segOverlap, segWidths]
  | cons s r ih =>
    have := ih (segsEven_cons.1 h).2
    have := (segK_bounds s).1
    have := (segsEven_cons.1 h).1.1
    simp only [segOverlap, segWidths]
    omega

private lemma segOverlap_cut (base t : ℤ) {l : List Segment} (h : segsEven l) :
    3 * (segOverlap base t l - 2 * l.length) ≤ 2 * max 0 (t - base) := by
  induction l with
  | nil => simp [segOverlap]
  | cons s r ih =>
    have := ih (segsEven_cons.1 h).2
    have := segsEven_len h
    rcases lt_or_ge (base + 3 * segLen (s :: r) / 2) t with hlt | hge
    · have := segOverlap_widths base t h
      have := segWidths_le h
      omega
    · simp only [segOverlap, List.length_cons]
      omega

theorem coordReadingPrev (i : ℕ) :
    reading (i + 1) ≠ none →
      ∃ z z', reading i = some z ∧ reading (i + 1) = some z' ∧ next z = some z' := by
  intro h
  rw [reading_succ] at h
  cases hz : reading i with
  | none => simp [hz] at h
  | some z =>
    rw [hz, Option.bind_some] at h
    obtain ⟨z', hn⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨z, z', rfl, by rw [reading_succ, hz, Option.bind_some, hn], hn⟩

theorem coordRPos (z z' : ReadingStart) :
    next z = some z' → ∃ r, stR z = some r ∧ 1 ≤ r ∧ (z.aux = true → 2 ≤ r) := by
  intro h
  obtain ⟨l, u, -, -, hp, -⟩ := next_inv h
  obtain ⟨-, h2, hnu⟩ := parse_bounds hp
  refine ⟨_, stR_parse hp, ?_, fun ha ↦ ?_⟩
  · split <;> omega
  · rw [ite_eq_left ha]
    exact h2

theorem coordPos (i : ℕ) :
    reading i ≠ none → posC i = some (cpos i) ∧ -(i : ℤ) ≤ cpos i := by
  induction i with
  | zero => exact fun _ ↦ ⟨rfl, le_refl 0⟩
  | succ i ih =>
    intro h
    obtain ⟨z, z', hz, hz', hn⟩ := coordReadingPrev i h
    obtain ⟨hc, hle⟩ := ih (by simp [hz])
    obtain ⟨r, hr, h1, -⟩ := coordRPos _ _ hn
    have e : posC (i + 1) = some (cpos i + r - stJ z') := by
      simp only [posC, hc, hz, hz', hr, Option.map_some]
    have e' : cpos (i + 1) = cpos i + r - stJ z' := by
      rw [cpos, e, Option.getD_some]
    have hj : stJ z' ≤ 2 := by
      unfold stJ
      split <;> omega
    exact ⟨by rw [e, e'], by omega⟩

theorem coordCStep (i : ℕ) :
    reading (i + 1) ≠ none →
      stR (rd i) = some (rlen i) ∧ cpos (i + 1) = bpos i - stJ (rd (i + 1)) := by
  intro h
  obtain ⟨z, z', hz, hz', hn⟩ := coordReadingPrev i h
  obtain ⟨hc, -⟩ := coordPos i (by simp [hz])
  obtain ⟨r, hr, -⟩ := coordRPos _ _ hn
  have hlen : rlen i = r := by rw [rlen, rd_reading hz, hr, Option.getD_some]
  refine ⟨by rw [rd_reading hz, hlen, hr], ?_⟩
  rw [bpos, hlen, rd_reading hz', cpos]
  simp only [posC, hc, hz, hz', hr, Option.map_some, Option.getD_some]

theorem coordXScale (z : ReadingStart) :
    z.aux = false → 0 < z.A →
      z.A = pow2 (stK z - 1) * stX z ∧ stX z % 2 = 1 ∧ 1 ≤ stK z := by
  intro haux ha
  obtain ⟨h0, o, hodd, -, he⟩ := nu2_dec ha
  have hK : stK z - 1 = nu2 z.A := by
    unfold stK
    omega
  have hx : stX z = o := by
    rw [stX_plain haux]
    conv_lhs => arg 1; rw [he]
    exact Int.mul_ediv_cancel_left _ (pow2_pos h0).ne'
  rw [hK, hx]
  exact ⟨he, hodd, by unfold stK; omega⟩

theorem coordU (z : ReadingStart) (o : ReadResult) (r : ℤ) :
    startOk z = true → read z = some o → stR z = some r → o.u = stX z / pow2 r := by
  intro _ hr hst
  obtain ⟨l, u, hp, rfl, -⟩ := read_inv hr
  rw [stR_parse hp, Option.some.injEq] at hst
  subst hst
  obtain ⟨ha, -, -, -, -, -, -, -, -, hu, -⟩ := parse_spec hp
  obtain ⟨-, -, hnu⟩ := parse_bounds hp
  obtain ⟨h0, -⟩ := nu2_dec ha
  change u = _
  rw [← hu]
  cases haux : z.aux with
  | true => simp [stX, haux]
  | false =>
    rw [stX_plain haux, ite_eq_right Bool.false_ne_true,
      Int.ediv_ediv_of_nonneg (pow2_nonneg _), ← pow2_add h0 (by omega),
      add_sub_cancel]

theorem coordEta (z z' : ReadingStart) :
    next z = some z' →
      (rdEta z = 1 ∨ rdEta z = 4) ∧ (rdE z % 2 = 0 ↔ rdEta z = 4) := by
  intro h
  obtain ⟨l, u, -, -, hp, -⟩ := next_inv h
  obtain ⟨-, d, s, t, -, hse, heta, -⟩ := parse_spec hp
  have he := segSum_even hse 3
  simp only [rdEta, rdE, readE, readSegs_parse hp]
  exact ⟨heta, by omega⟩

theorem coord11X (z z' : ReadingStart) (r : ℤ) :
    next z = some z' → stR z = some r →
      stX z' =
        pow2 (stJ z') * (stX z / pow2 r) + retDelta z z' + retBigT z z'
          - pow2 (stJ z') * (rdE z - rdEta z) / 2 := by
  intro h hst
  obtain ⟨l, u, hok, hread, hp, -, hn⟩ := next_inv h
  have hu : u = stX z / pow2 r := coordU z _ r hok hread hst
  rw [← hu]
  obtain ⟨heta, heven⟩ := coordEta _ _ h
  obtain ⟨-, d, s, t, -, hse, -⟩ := parse_spec hp
  obtain ⟨k, hk⟩ : ∃ k, segSum 3 l = 2 * k :=
    ⟨segSum 3 l / 2, by have := segSum_even hse 3; omega⟩
  simp only [rdEta, rdE, readE, readSegs_parse hp, hk] at heta heven ⊢
  have half : ∀ c : ℤ, c * (segEta l + 2 * k - segEta l) / 2 = c * k := fun c ↦ by
    rw [show c * (segEta l + 2 * k - segEta l) = c * k * 2 by ring]
    exact Int.mul_ediv_cancel _ two_ne_zero
  rw [half]
  have p0 : pow2 0 = 1 := rfl
  have p2 : pow2 2 = 4 := rfl
  have j0 : ∀ w : ReadingStart, w.aux = true → stJ w = 0 ∧ stX w = w.A := fun w hw ↦ by
    simp [stJ, stX, hw]
  have j2 : ∀ w : ReadingStart, w.aux = false → stJ w = 2 := fun w hw ↦ by
    simp [stJ, hw]
  cases hz : z.h with
  | S =>
    simp only [nextRaw, hz, readE, hk] at hn
    obtain ⟨haux, hx⟩ := ret_inv hn
    simp only [retDelta, retBigT, topPlus, topMinus, hz, rdEta, rdD, rdL, rdQ,
      readSegs_parse hp]
    rw [j2 _ haux, hx, p2]
    omega
  | H =>
    simp only [nextRaw, hz, readE, hk] at hn
    split_ifs at hn
    obtain ⟨haux, hx⟩ := ret_inv hn
    simp only [retDelta, retBigT, topPlus, topMinus, hz, rdEta, rdD, rdL, rdQ,
      readSegs_parse hp]
    rw [j2 _ haux, hx, p2]
    omega
  | blank =>
    simp only [nextRaw, hz, readE, hk] at hn
    simp only [retDelta, retBigT, topPlus, topMinus, hz, rdEta, rdD, rdE, readE,
      readSegs_parse hp, hk, sub_zero]
    split_ifs at hn with g he hf
    · obtain rfl := Option.some.inj hn
      obtain ⟨e0, ex⟩ := j0 ⟨readD z.M l,
        blankY (readD z.M l) u (segEta l + 2 * k) + 1
          - pow2 (Nat.log2 (blankY (readD z.M l) u (segEta l + 2 * k)).toNat),
        .S, Nat.log2 (blankY (readD z.M l) u (segEta l + 2 * k)).toNat, true⟩ rfl
      simp only [e0, ex, p0, he, ↓reduceIte]
      have e4 := heven.1 he
      dsimp only [blankY]
      omega
    · obtain rfl := Option.some.inj hn
      obtain ⟨e0, ex⟩ := j0 ⟨readD z.M l + 1,
        blankY (readD z.M l) u (segEta l + 2 * k) + 1, .H, readD z.M l, true⟩ rfl
      simp only [e0, ex, p0, he, ↓reduceIte]
      have e1 : segEta l = 1 := by omega
      dsimp only [blankY]
      omega
    · obtain ⟨haux, hx⟩ := ret_inv hn
      simp only [j2 _ haux, hx, p2, haux, Bool.false_eq_true, ↓reduceIte]
      have e1 : segEta l = 1 := by omega
      have hD : 1 ≤ readD z.M l := by omega
      have h1 : pow2 (readD z.M l + 1) = 4 * pow2 (readD z.M l - 1) := by
        rw [show readD z.M l + 1 = 2 + (readD z.M l - 1) by ring,
          pow2_add zero_le_two (by omega), p2]
      have h2 : pow2 (readD z.M l + 1 + 1) = 4 * pow2 (readD z.M l) := by
        rw [show readD z.M l + 1 + 1 = 2 + readD z.M l by ring,
          pow2_add zero_le_two (by omega), p2]
      rw [h1, h2]
      dsimp only [blankY]
      omega

theorem coord11 (s : ℤ) (i : ℕ) :
    reading (i + 1) ≠ none → (i : ℤ) + 2 ≤ s →
      Zs s (i + 1) =
        pow2 (s + bpos i) * (Zs s i / pow2 (s + bpos i))
          + dlt i * pow2 (s + cpos (i + 1)) + Gstar s i - Vt s i := by
  intro h hs
  obtain ⟨z, z', hz, hz', hn⟩ := coordReadingPrev i h
  obtain ⟨-, hci⟩ := coordPos i (by simp [hz])
  obtain ⟨-, hci'⟩ := coordPos (i + 1) h
  obtain ⟨hst, hstep⟩ := coordCStep i h
  unfold Zs dlt Gstar Tplus Tminus headTerm Vt vc vsegs
  unfold bpos at *
  rw [rd_reading hz, rd_reading hz'] at *
  obtain ⟨r, hr, hr1, -⟩ := coordRPos _ _ hn
  obtain rfl : rlen i = r := Option.some.inj (hst.symm.trans hr)
  have hx := coord11X _ _ _ hn hst
  obtain ⟨l, u, -, -, hp, -⟩ := next_inv hn
  obtain ⟨-, d, q, t, hl, hse, -⟩ := parse_spec hp
  obtain ⟨k, hk⟩ : ∃ k, segSum 3 l = 2 * k :=
    ⟨segSum 3 l / 2, by have := segSum_even hse 3; omega⟩
  simp only [rdE, rdEta, readE, retBigT, readSegs_parse hp] at hx ⊢
  rw [show pow2 (stJ z') * (segEta l + segSum 3 l - segEta l)
      = pow2 (stJ z') * k * 2 by rw [hk]; ring,
    Int.mul_ediv_cancel _ two_ne_zero] at hx
  have hj : 0 ≤ stJ z' ∧ stJ z' ≤ 2 := by
    unfold stJ
    split <;> omega
  have hquot : pow2 (s + cpos i) * stX z / pow2 (s + (cpos i + rlen i))
      = stX z / pow2 (rlen i) := by
    rw [← add_assoc, pow2_add (by omega : 0 ≤ s + cpos i) (by omega : 0 ≤ rlen i)]
    exact Int.mul_ediv_mul_of_pos _ _ (pow2_pos (by omega))
  rw [hquot]
  have hbase : 0 ≤ s + (cpos i + rlen i) - 1 := by omega
  have hsum : (if z.aux then 0 else segHead (s + (cpos i + rlen i) - 1) 3 l)
      + segWeight (s + (cpos i + rlen i) - 1) (if z.aux then 3 else 1)
          (if z.aux then l else l.tail)
      = segSum 3 l * pow2 (s + (cpos i + rlen i) - 1) := by
    rw [← segWeight_sum hbase hse 3]
    cases z.aux
    · rw [hl]
      rfl
    · simp
  have hpow : pow2 (s + (cpos i + rlen i)) = pow2 (stJ z') * pow2 (s + cpos (i + 1)) := by
    rw [← pow2_add hj.1 (by omega)]
    congr 1
    omega
  have hpow' : 2 * pow2 (s + (cpos i + rlen i) - 1)
      = pow2 (stJ z') * pow2 (s + cpos (i + 1)) := by
    rw [← hpow, show (2 : ℤ) = pow2 1 from rfl, ← pow2_add zero_le_one hbase,
      add_sub_cancel]
  rw [hk] at hsum
  rw [hpow, hx]
  linear_combination hsum + k * hpow'

theorem coord12 (z z' : ReadingStart) :
    next z = some z' → -pow2 (stJ z') ≤ retDelta z z' ∧ retDelta z z' < pow2 (stJ z') := by
  intro h
  obtain ⟨heta, -⟩ := coordEta _ _ h
  obtain ⟨l, u, -, -, hp, -, hn⟩ := next_inv h
  have p0 : pow2 0 = 1 := rfl
  have p2 : pow2 2 = 4 := rfl
  have j2 : ∀ w : ReadingStart, w.aux = false → stJ w = 2 := fun w hw ↦ by
    simp [stJ, hw]
  cases hz : z.h with
  | S =>
    simp only [nextRaw, hz] at hn
    obtain ⟨haux, -⟩ := ret_inv hn
    simp only [retDelta, hz, j2 _ haux, p2]
    omega
  | H =>
    simp only [nextRaw, hz] at hn
    split_ifs at hn
    obtain ⟨haux, -⟩ := ret_inv hn
    simp only [retDelta, hz, j2 _ haux, p2]
    omega
  | blank =>
    simp only [nextRaw, hz] at hn
    simp only [retDelta, hz]
    split_ifs at hn
    iterate 2
      obtain rfl := Option.some.inj hn
      simp only [stJ, ite_true, p0]
      omega
    obtain ⟨haux, -⟩ := ret_inv hn
    rw [j2 _ haux, haux, p2, ite_eq_right Bool.false_ne_true]
    omega

theorem coord13 (s : ℤ) (i : ℕ) :
    reading (i + 1) ≠ none → (rd i).aux = false → (i : ℤ) + 2 ≤ s →
      let P := bpos i - 1 + 3 * rdQ (rd i) / 2
      let Q := P + stK (rd i) + 2
      headTerm s i = pow2 (s + Q) - 3 * pow2 (s + P) := by
  intro h haux hs P Q
  obtain ⟨z, z', hz, -, hn⟩ := coordReadingPrev i h
  obtain ⟨-, hci⟩ := coordPos i (by simp [hz])
  obtain ⟨hst, -⟩ := coordCStep i h
  obtain ⟨r, hr, hr1, -⟩ := coordRPos _ _ hn
  rw [rd_reading hz] at haux hst
  have er : rlen i = r := Option.some.inj (hst.symm.trans hr)
  obtain ⟨l, u, -, -, hp, -⟩ := next_inv hn
  obtain ⟨ha, d, q, t, hl, hse, -, -, hnu, -⟩ := parse_spec hp
  obtain ⟨h0, -⟩ := nu2_dec ha
  have hK : segK (d, q) = stK z := by
    unfold stK
    omega
  have hK0 : 0 ≤ stK z := by
    unfold stK
    omega
  have hlen := (segsEven_len hse).1
  have hP : P = bpos i - 1 + 3 * segLen l / 2 := by
    simp only [P, rdQ, rd_reading hz, readSegs_parse hp]
  have hQ : Q = P + stK z + 2 := by simp only [Q, rd_reading hz]
  have hh : segHead (s + bpos i - 1) 3 l
      = (pow2 (stK z + 2) - 3) * pow2 (s + P) := by
    rw [hP, ← hK, hl, segHead]
    congr 2
    omega
  have hP0 : 0 ≤ s + P := by
    rw [hP, bpos, er]
    omega
  rw [headTerm, rd_reading hz, haux, ite_eq_right Bool.false_ne_true, readSegs_parse hp, hh, hQ,
    show s + (P + stK z + 2) = stK z + 2 + (s + P) by ring,
    pow2_add (by omega : 0 ≤ stK z + 2) hP0]
  ring

theorem coord14 (z z' : ReadingStart) (pre : List Segment) (sg : Segment)
    (post : List Segment) (r : ℤ) :
    next z = some z' → stR z = some r →
      readSegs z = pre ++ sg :: post →
      (z.aux = false → pre ≠ []) →
      let Sv := segLen (sg :: post)
      2 ≤ Sv ∧ Sv % 2 = 0 ∧ (0 ≤ r - Sv ∧ r - Sv < r) ∧
        (pre = [] → z.aux = true ∧ Sv = r) ∧
        (pre ≠ [] → zTestBit (stX z) (r - Sv - 2) = true) := by
  intro h hst hsegs hpre Sv
  obtain ⟨l, u, -, -, hp, -⟩ := next_inv h
  rw [readSegs_parse hp] at hsegs
  rw [stR_parse hp, Option.some.injEq] at hst
  subst hst
  obtain ⟨ha, d, q, t, hl, hse, -, hs, hnu, -, hbit⟩ := parse_spec hp
  obtain ⟨-, -, hnul⟩ := parse_bounds hp
  obtain ⟨h0, -⟩ := nu2_dec ha
  have hboth : segsEven pre ∧ segsEven (sg :: post) := by
    rwa [hsegs, segsEven_append] at hse
  have hS2 : 2 ≤ Sv := segsEven_cons_len hboth.2
  have hSe : Sv % 2 = 0 := (segsEven_len hboth.2).2
  have hlen : segLen l = segLen pre + Sv := by rw [hsegs, segLen_append]
  have hfirst : pre ≠ [] → nu2 z.A = d - 2 ∧ d ≤ segLen pre ∧ 2 ≤ segLen pre := by
    intro hne
    obtain _ | ⟨a, pre'⟩ := pre
    · exact absurd rfl hne
    rw [hl, List.cons_append, List.cons.injEq] at hsegs
    obtain ⟨rfl, ht⟩ := hsegs
    have eq : q = .one := hs (by simp [ht])
    have hp2 := segsEven_cons_len hboth.1
    have hp0 := (segsEven_len (segsEven_cons.1 hboth.1).2).1
    have eK : segK (d, q) = d - 1 := by
      subst eq
      simp only [segK]
      omega
    rw [segLen_cons] at hp2 ⊢
    dsimp only at hp2 ⊢
    omega
  have hnil : pre = [] → z.aux = true ∧ segLen l = Sv := by
    intro e
    refine ⟨?_, by rw [hlen, e]; simp [segLen]⟩
    cases haux : z.aux with
    | true => rfl
    | false => exact absurd e (hpre haux)
  have hr : 0 ≤ (if z.aux then segLen l else segLen l - nu2 z.A) - Sv := by
    by_cases e : pre = []
    · obtain ⟨e1, e2⟩ := hnil e
      rw [ite_eq_left e1, e2, sub_self]
    · have := hfirst e
      split <;> omega
  refine ⟨hS2, hSe, ⟨hr, by omega⟩, fun e ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨e1, e2⟩ := hnil e
    exact ⟨e1, by rw [ite_eq_left e1, e2]⟩
  · have hf := hfirst e
    have hb := hbit _ _ _ hsegs e
    cases haux : z.aux with
    | true =>
      rw [ite_eq_left rfl, stX, haux, ite_eq_left rfl,
        show segLen l - Sv - 2 = segLen pre - 2 by omega]
      exact hb
    | false =>
      rw [ite_eq_right Bool.false_ne_true, stX_plain haux]
      rw [zTestBit, ite_eq_left (by omega : 0 ≤ segLen pre - 2)] at hb
      rw [zTestBit, ite_eq_left (by omega : 0 ≤ segLen l - nu2 z.A - Sv - 2)]
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ha.le
      rw [hn] at hb ⊢ h0 hf hnul ⊢
      obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hv, pow2_natCast, ← Int.natCast_ediv]
      change Nat.testBit (n / 2 ^ v) _ = true
      rw [Nat.testBit_div_two_pow,
        show (segLen l - (v : ℤ) - Sv - 2).toNat + v = (segLen pre - 2).toNat by omega]
      exact hb

theorem coord15 (z z' : ReadingStart) (r t : ℤ) :
    next z = some z' → stR z = some r →
      let n : ℤ := (vsegs z).length
      segWidths (vsegs z) ≤ r + 2 * n ∧
        segOverlap (r - 1) t (vsegs z) - 2 * n ≤ r ∧
        3 * (segOverlap (r - 1) t (vsegs z) - 2 * n) ≤ 2 * max 0 (t - r + 1) := by
  intro h hst n
  obtain ⟨l, u, -, -, hp, -⟩ := next_inv h
  rw [stR_parse hp, Option.some.injEq] at hst
  obtain ⟨-, d, q, t', hl, hse, -, -, hnu, -⟩ := parse_spec hp
  have hv : segsEven (vsegs z) ∧ segLen (vsegs z) ≤ r := by
    rw [vsegs, readSegs_parse hp, ← hst]
    cases z.aux with
    | true => exact ⟨hse, le_refl _⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hl, List.tail_cons,
        segLen_cons]
      rw [hl] at hse
      have := (segK_bounds (d, q)).2
      dsimp only at this ⊢
      exact ⟨(segsEven_cons.1 hse).2, by omega⟩
  have hw := segWidths_le hv.1
  have ho := segOverlap_widths (r - 1) t hv.1
  have hc := segOverlap_cut (r - 1) t hv.1
  have hr := hv.2
  simp only [n]
  omega

end BusyBeaver.BB6.W28
