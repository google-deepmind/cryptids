module

public import BusyBeaver.BB6.W28.Count
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace BusyBeaver.BB6.W28

def originPt (t : ℕ) : Prop := reading t ≠ none ∧ isMain t ∧ zc t = 0

def SRun (t z : ℕ) : Prop :=
  originPt t ∧
    ∀ k, k < z → reading (t + k) ≠ none ∧ isMain (t + k) ∧ (rd (t + k)).h = .S

def tab : ℕ → ℤ × ℤ
  | 0 => (256, 384)
  | y + 1 => ((tab y).1 + 5 * (tab y).2 / 2, 3 * (tab y).1 / 2)

def tL (z : ℕ) : ℤ := 2 * (tab z).1

def tA (z : ℕ) : ℤ := 3 * (tab z).2

def tC (z : ℕ) : ℤ := 5 * (tab z).2

def prevTop (s : ℤ) (i : ℕ) : ℤ :=
  if (rd (i - 1)).aux then Tplus s (i - 2) - Tminus s (i - 1) + Tplus s (i - 1)
  else Tplus s (i - 1)

def grp1 (s : ℤ) (m : ℕ) : ℤ :=
  (if m = 0 then Zs s 0 else prevTop s m)
    - match (rd m).h with
      | .S => 3 * pow2 (s + cpos m + Lz m)
      | _ => 0

def pending (s : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then Zs s 0
  else if (rd n).aux then Tplus s (n - 1) else prevTop s n

def onesBetween (s : ℤ) (n : ℕ) (L a b : ℤ) : Prop :=
  ∀ k,
    (a * 10000 + 1024) * L ≤ 5120000 * k →
    5120000 * k < (b * 10000 - 1024) * L →
    zTestBit (Gv s n) (s + k) = true

private theorem hiPowOf {a : ℤ} (ha : 0 ≤ a) : pow2 a = 2 ^ a.toNat := by
  unfold pow2
  rw [ite_eq_left ha]

private theorem hiPowNonneg (a : ℤ) : 0 ≤ pow2 a := by
  unfold pow2
  split_ifs <;> positivity

private theorem hiPowPos {a : ℤ} (ha : 0 ≤ a) : 0 < pow2 a := by
  rw [hiPowOf ha]
  positivity

private theorem hiPowAdd {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pow2 a * pow2 b = pow2 (a + b) := by
  rw [hiPowOf ha, hiPowOf hb, hiPowOf (add_nonneg ha hb), Int.toNat_add ha hb, pow_add]

private theorem hiPowLe {a b : ℤ} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  unfold pow2
  split_ifs with h1 h2
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · omega
  · positivity
  · exact le_rfl

private theorem hiPowSucc {a : ℤ} (ha : 0 ≤ a) : pow2 (a + 1) = 2 * pow2 a := by
  rw [← hiPowAdd ha (show (0 : ℤ) ≤ 1 by norm_num), show pow2 1 = 2 from rfl, mul_comm]

private theorem hiPowDouble {a : ℤ} (ha : 1 ≤ a) : pow2 a = 2 * pow2 (a - 1) := by
  rw [← hiPowSucc (show 0 ≤ a - 1 by omega), sub_add_cancel]

private theorem hiPowTwo {a : ℤ} (ha : 0 ≤ a) : pow2 (a + 2) = 4 * pow2 a := by
  rw [← hiPowAdd ha (show (0 : ℤ) ≤ 2 by norm_num), show pow2 2 = 4 from rfl, mul_comm]

private theorem hiPowThree {a : ℤ} (ha : 0 ≤ a) : pow2 (a + 3) = 8 * pow2 a := by
  rw [← hiPowAdd ha (show (0 : ℤ) ≤ 3 by norm_num), show pow2 3 = 8 from rfl, mul_comm]

private theorem hiPowDvd {a b : ℤ} (ha : 0 ≤ a) (h : a ≤ b) : pow2 a ∣ pow2 b :=
  ⟨pow2 (b - a), by rw [hiPowAdd ha (sub_nonneg.mpr h), add_sub_cancel]⟩

private theorem hiAbsMulLe {a b c : ℤ} (hc : 0 ≤ c) (h1 : -b ≤ a * c) (h2 : a * c ≤ b) :
    |a| * c ≤ b := by
  have h := abs_le.mpr ⟨h1, h2⟩
  rwa [abs_mul, abs_of_nonneg hc] at h

private theorem hiAbsMulLt {a b c : ℤ} (hc : 0 ≤ c) (h1 : -b < a * c) (h2 : a * c < b) :
    |a| * c < b := by
  have h := abs_lt.mpr ⟨h1, h2⟩
  rwa [abs_mul, abs_of_nonneg hc] at h

private theorem hiAbsElimLe {a b c : ℤ} (hc : 0 ≤ c) (h : |a| * c ≤ b) :
    -b ≤ a * c ∧ a * c ≤ b :=
  abs_le.mp (by rwa [abs_mul, abs_of_nonneg hc])

private theorem hiAbsElimLt {a b c : ℤ} (hc : 0 ≤ c) (h : |a| * c < b) :
    -b < a * c ∧ a * c < b :=
  abs_lt.mp (by rwa [abs_mul, abs_of_nonneg hc])

private theorem hiTestBit (x n : ℤ) (hn : 0 ≤ n) :
    zTestBit x n = decide (x / pow2 n % 2 = 1) := by
  unfold zTestBit
  rw [ite_eq_left hn, hiPowOf hn]
  generalize n.toNat = k
  cases x with
  | ofNat m =>
    change m.testBit k = decide ((m : ℤ) / 2 ^ k % 2 = 1)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    refine decide_eq_decide.mpr ?_
    have h : (m : ℤ) / 2 ^ k % 2 = ((m / 2 ^ k % 2 : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [h]
    exact Nat.cast_eq_one.symm
  | negSucc m =>
    change (!m.testBit k) = decide (Int.negSucc m / 2 ^ k % 2 = 1)
    have h : Int.negSucc m / 2 ^ k = -(((m / 2 ^ k : ℕ) : ℤ)) - 1 := by
      rw [Int.negSucc_ediv m (by positivity)]
      have h' : (m : ℤ).ediv (2 ^ k) = ((m / 2 ^ k : ℕ) : ℤ) := by
        push_cast
        rfl
      rw [h']
      ring
    rw [h, Nat.testBit_eq_decide_div_mod_eq, ← decide_not]
    exact decide_eq_decide.mpr (by omega)

theorem highRunNeg (R H v w k : ℤ) :
    0 ≤ v → -pow2 v < R → R < 0 → pow2 w ∣ H → v ≤ k ∧ k < w →
      zTestBit (R + H) k = true := by
  intro hv h1 h2 ⟨c, hc⟩ ⟨hk1, hk2⟩
  have hk : 0 ≤ k := by omega
  have hp := hiPowPos hk
  have hle := hiPowLe hk1
  have hw : pow2 w = pow2 (w - k - 1) * 2 * pow2 k := by
    rw [mul_comm (pow2 (w - k - 1)) 2, ← hiPowSucc (by omega),
      hiPowAdd (by omega) hk]
    congr 1
    omega
  have hsum : R + H = (R + pow2 k) + (pow2 (w - k - 1) * c * 2 - 1) * pow2 k := by
    rw [hc, hw]
    ring
  rw [hiTestBit _ _ hk]
  refine decide_eq_true ?_
  rw [hsum, Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

theorem highRunPos (R H v w k : ℤ) :
    0 ≤ v → 0 ≤ R → R < pow2 v → pow2 w ∣ H → v ≤ k ∧ k < w →
      zTestBit (R + H) k = false := by
  intro hv h1 h2 ⟨c, hc⟩ ⟨hk1, hk2⟩
  have hk : 0 ≤ k := by omega
  have hp := hiPowPos hk
  have hle := hiPowLe hk1
  have hw : pow2 w = pow2 (w - k - 1) * 2 * pow2 k := by
    rw [mul_comm (pow2 (w - k - 1)) 2, ← hiPowSucc (by omega),
      hiPowAdd (by omega) hk]
    congr 1
    omega
  have hsum : R + H = R + (pow2 (w - k - 1) * c * 2) * pow2 k := by
    rw [hc, hw]
    ring
  rw [hiTestBit _ _ hk]
  refine decide_eq_false ?_
  rw [hsum, Int.add_mul_ediv_right _ _ hp.ne', Int.ediv_eq_zero_of_lt h1 (by omega)]
  omega

private theorem hiBnd {n m : ℕ} (h : bounded n) (hm : m ≤ n) : bounded m :=
  fun i hi ↦ h i (by omega)

private theorem hiRd {n i : ℕ} (h : bounded n) (hi : i ≤ n) : reading i = some (rd i) := by
  have hr := lenReal i (hiBnd h hi)
  unfold rd
  cases hc : reading i with
  | none => exact absurd hc hr
  | some z => rfl

private theorem hiSome {n i : ℕ} (h : bounded n) (hi : i ≤ n) : reading i ≠ none := by
  rw [hiRd h hi]
  exact Option.some_ne_none _

private theorem hiNext {n i : ℕ} (h : bounded n) (hi : i < n) :
    next (rd i) = some (rd (i + 1)) := by
  obtain ⟨z, z', hz, hz', hn⟩ := coordReadingPrev i (hiSome h (show i + 1 ≤ n by omega))
  unfold rd
  rw [hz, hz']
  exact hn

private theorem hiNu2 (e k : ℤ) (he : 0 ≤ e) (hk : 0 ≤ k) : nu2 (pow2 e * (2 * k + 1)) = e := by
  have h : pow2 e * (2 * k + 1) = ((2 ^ e.toNat * (2 * k.toNat + 1) : ℕ) : ℤ) := by
    rw [hiPowOf he]
    push_cast
    rw [Int.toNat_of_nonneg hk]
  unfold nu2
  rw [h, Int.toNat_natCast, padicValNat_base_pow_mul (by norm_num) (by omega),
    padicValNat.eq_zero_of_not_dvd (by omega)]
  omega

private theorem hiOkMain {z : ReadingStart} (h : startOk z = true) (ha : z.aux = false) :
    z.p = z.M - 1 ∧ z.h ≠ .H ∧ 0 < z.A := by
  simp only [startOk, startInRange, ha, Bool.and_eq_true, decide_eq_true_eq,
    Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨⟨hA, _⟩, _⟩, hp, hh⟩ := h
  exact ⟨hp, hh, hA⟩

private theorem hiOkAux {z : ReadingStart} (h : startOk z = true) (ha : z.aux = true) :
    z.h ≠ .blank ∧ (z.p = z.M - 2 ∨ z.p = z.M - 1) := by
  simp only [startOk, ha, Bool.and_eq_true, decide_eq_true_eq, ite_true] at h
  exact ⟨h.2, h.1.2⟩

private theorem hiNextInv {z z' : ReadingStart} (h : next z = some z') :
    startOk z = true ∧ ∃ o, read z = some o ∧ nextRaw z o = some z' := by
  unfold next at h
  split_ifs at h with hs
  obtain ⟨o, ho, hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨hs, o, ho, (Option.filter_eq_some_iff.mp hf).1⟩

private theorem hiReadFields {z : ReadingStart} {o : ReadResult} (h : read z = some o) :
    o.D = rdD z ∧ o.e = rdE z ∧ o.q = rdQ z := by
  unfold read at h
  unfold rdD rdE rdQ readSegs
  cases hp : parse z.A with
  | none =>
    rw [hp] at h
    exact absurd h (by simp)
  | some lu =>
    obtain ⟨l, u⟩ := lu
    simp only [hp] at h ⊢
    split_ifs at h
    injection h with h
    subst h
    exact ⟨rfl, rfl, rfl⟩

private theorem hiRet {d v a : ℤ} {z' : ReadingStart} (h : ret d v a = some z') :
    z'.aux = false ∧ z'.h ≠ .H ∧ 0 ≤ d ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ stL z' = d + 1 + β := by
  unfold ret at h
  split_ifs at h with hc
  injection h with h
  subst h
  obtain ⟨hv, hvd, hJ, -⟩ := hc
  have hd : 0 ≤ d := by
    by_contra hn
    have h0 : pow2 d = 0 := by
      unfold pow2
      rw [ite_eq_right hn]
    omega
  have hβ : 0 ≤ retBeta a ∧ retBeta a ≤ 1 := by
    unfold retBeta
    omega
  refine ⟨rfl, ?_, hd, retBeta a, hβ.1, hβ.2, ?_⟩
  · unfold retStart
    dsimp only
    split_ifs <;> exact Mark.noConfusion
  · have hA : (retStart d v a).A = pow2 (retJ a - 1) * (2 * (pow2 d - v) + 1) := by
      unfold retStart
      dsimp only
      rw [hiPowSucc hd]
      ring
    unfold stL stK
    rw [hA, hiNu2 _ _ (by omega) (by omega)]
    unfold retStart retN
    dsimp only
    omega

private theorem hiStepNonblank {z z' : ReadingStart} (h : next z = some z') (hh : z.h ≠ .blank) :
    z'.aux = false ∧ 0 ≤ rdD z ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ stL z' = rdD z + 1 + β := by
  obtain ⟨-, o, hr, hn⟩ := hiNextInv h
  obtain ⟨hD, -, -⟩ := hiReadFields hr
  unfold nextRaw at hn
  dsimp only at hn
  rw [hD] at hn
  cases hz : z.h with
  | blank => exact absurd hz hh
  | S =>
    rw [hz] at hn
    obtain ⟨h1, -, h2, h3⟩ := hiRet hn
    exact ⟨h1, h2, h3⟩
  | H =>
    rw [hz] at hn
    dsimp only at hn
    split_ifs at hn
    obtain ⟨h1, -, h2, h3⟩ := hiRet hn
    exact ⟨h1, h2, h3⟩

private theorem hiStepMain {z z' : ReadingStart} (h : next z = some z') (ha : z'.aux = false) :
    ∃ d β, (d = rdD z ∨ d = rdD z + 1) ∧ 0 ≤ β ∧ β ≤ 1 ∧ stL z' = d + 1 + β ∧ 0 ≤ rdD z := by
  by_cases hh : z.h = .blank
  swap
  · obtain ⟨-, hD, β, h1, h2, h3⟩ := hiStepNonblank h hh
    exact ⟨rdD z, β, Or.inl rfl, h1, h2, h3, hD⟩
  obtain ⟨-, o, hr, hn⟩ := hiNextInv h
  obtain ⟨hD, -, -⟩ := hiReadFields hr
  unfold nextRaw at hn
  dsimp only at hn
  rw [hD, hh] at hn
  dsimp only at hn
  split_ifs at hn with c1 c2 c3
  · injection hn with hn
    subst hn
    exact absurd ha (by simp)
  · injection hn with hn
    subst hn
    exact absurd ha (by simp)
  · obtain ⟨-, -, -, β, h1, h2, h3⟩ := hiRet hn
    exact ⟨rdD z + 1, β, Or.inr rfl, h1, h2, h3, by omega⟩

private theorem hiStepAux {z z' : ReadingStart} (h : next z = some z') (ha : z'.aux = true) :
    z.h = .blank ∧
      ((rdE z % 2 = 0 ∧ z'.h = .S ∧ z'.M = rdD z ∧ (z'.p = rdD z - 2 ∨ z'.p = rdD z - 1)) ∨
        (¬rdE z % 2 = 0 ∧ z'.h = .H ∧ z'.M = rdD z + 1 ∧ z'.p = rdD z)) := by
  have hh : z.h = .blank := by
    by_contra hc
    have h1 := (hiStepNonblank h hc).1
    rw [h1] at ha
    exact Bool.false_ne_true ha
  refine ⟨hh, ?_⟩
  obtain ⟨-, o, hr, hn⟩ := hiNextInv h
  obtain ⟨hD, he, -⟩ := hiReadFields hr
  unfold nextRaw at hn
  dsimp only at hn
  rw [hD, he, hh] at hn
  dsimp only at hn
  split_ifs at hn with c1 c2 c3
  · injection hn with hn
    subst hn
    refine Or.inl ⟨c2, rfl, rfl, ?_⟩
    exact c1.2.2
  · injection hn with hn
    subst hn
    exact Or.inr ⟨c2, rfl, rfl, rfl⟩
  · have h1 := (hiRet hn).1
    rw [h1] at ha
    exact absurd ha Bool.false_ne_true

private theorem hiM (i : ℕ) : Mz i = Lz i + Kz i := by
  unfold Mz Lz Kz stL
  omega

private theorem hiH {n i : ℕ} (hb : bounded n) (hi : i < n) (hm : isMain i) :
    (rd i).h = .S ∨ (rd i).h = .blank := by
  have hok := (hiNextInv (hiNext hb hi)).1
  have hh := (hiOkMain hok hm).2.1
  cases hc : (rd i).h with
  | blank => exact Or.inr rfl
  | S => exact Or.inl rfl
  | H => exact absurd hc hh

private theorem hiMain0 : isMain 0 := by
  obtain ⟨w, hw, ha, -⟩ := initReading0
  unfold isMain rd
  rw [hw]
  exact ha

private theorem hiAuxPred {n i : ℕ} (hb : bounded n) (hi : i ≤ n) (ha : (rd i).aux = true) :
    ∃ j, i = j + 1 ∧ isMain j ∧ (rd j).h = .blank := by
  cases i with
  | zero =>
    have h0 := hiMain0
    unfold isMain at h0
    rw [h0] at ha
    exact absurd ha Bool.false_ne_true
  | succ j =>
    have hn := hiNext hb (show j < n by omega)
    have hh := (hiStepAux hn ha).1
    refine ⟨j, rfl, ?_, hh⟩
    cases hc : (rd j).aux with
    | false => exact hc
    | true => exact absurd hh (hiOkAux (hiNextInv hn).1 hc).1

private theorem hiMainPred {n i : ℕ} (hb : bounded n) (hi : i ≤ n) (hm : isMain i)
    (h0 : i ≠ 0) : ∃ j, nextMain j i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hr := hiSome hb hi
  cases hc : (rd k).aux with
  | false => exact ⟨k, hc, hm, hr, Or.inl rfl⟩
  | true =>
    obtain ⟨j, rfl, hj, -⟩ := hiAuxPred hb (show k ≤ n by omega) hc
    exact ⟨j, hj, hm, hr, Or.inr ⟨rfl, hc⟩⟩

private theorem hiNextLt {i j : ℕ} (h : nextMain i j) : i < j ∧ j ≤ i + 2 := by
  obtain ⟨-, -, -, h | ⟨h, -⟩⟩ := h <;> omega

private theorem hiPrev {n i j : ℕ} (hb : bounded n) (hj : j ≤ n) (hij : i < j) (hi : isMain i)
    (hm : isMain j) : ∃ j0, nextMain j0 j ∧ i ≤ j0 ∧ j0 < j := by
  obtain ⟨j0, h0⟩ := hiMainPred hb hj hm (by omega)
  refine ⟨j0, h0, ?_, (hiNextLt h0).1⟩
  obtain ⟨-, -, -, h | ⟨h, ha⟩⟩ := h0
  · omega
  · by_contra hc
    have he : i = j0 + 1 := by omega
    unfold isMain at hi
    rw [he, ha] at hi
    exact Bool.false_ne_true hi.symm

private theorem hiSnd {i : ℕ} (h : isMain i) : (roundInfo i).2 = (rd i).h := by
  cases i with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w, rd 0 = w := ⟨_, rfl⟩
    rw [roundInfo, hw]
  | succ j =>
    unfold isMain at h
    rw [roundInfo]
    simp only [h, Bool.false_eq_true, ite_false]

private theorem hiZcStep (j : ℕ) (h : (rd (j + 1)).aux = false) :
    zc (j + 1) = if (roundInfo j).2 = .S then zc j + 1 else 0 := by
  unfold zc
  rw [roundInfo]
  simp only [h, Bool.false_eq_true, ite_false]
  cases (roundInfo j).2 <;> rfl

private theorem hiZcNext {i i' : ℕ} (h : nextMain i i') :
    ((rd i).h = .S → zc i' = zc i + 1) ∧ ((rd i).h ≠ .S → zc i' = 0) := by
  obtain ⟨hm, hm', -, h⟩ := h
  have key : zc i' = if (rd i).h = .S then zc i + 1 else 0 := by
    obtain rfl | ⟨rfl, ha⟩ := h
    · rw [hiZcStep i hm', hiSnd hm]
    · have h1 : roundInfo (i + 1) = roundInfo i := by
        rw [roundInfo]
        simp only [ha, ite_true]
      have h2 : zc (i + 1) = zc i := by
        unfold zc
        rw [h1]
      rw [hiZcStep (i + 1) hm', h1, h2, hiSnd hm]
  exact ⟨fun hs ↦ by rw [key, ite_eq_left hs], fun hs ↦ by rw [key, ite_eq_right hs]⟩

theorem highSRun (t z : ℕ) :
    SRun t z → bounded (t + z) →
      reading (t + z) ≠ none ∧ isMain (t + z) ∧ zc (t + z) = z := by
  intro ⟨ho, hk⟩ hb
  induction z with
  | zero => exact ho
  | succ z ih =>
    obtain ⟨-, hm, hh⟩ := hk z (by omega)
    have hn := hiNext (i := t + z) hb (by omega)
    have ha : isMain (t + z + 1) := (hiStepNonblank hn (by rw [hh]; exact Mark.noConfusion)).1
    have hr : reading (t + z + 1) ≠ none := hiSome (n := t + (z + 1)) hb le_rfl
    obtain ⟨-, -, hzc⟩ := ih (fun k hk' ↦ hk k (by omega)) (hiBnd hb (by omega))
    have hx : zc (t + z + 1) = zc (t + z) + 1 := (hiZcNext ⟨hm, ha, hr, Or.inl rfl⟩).1 hh
    exact ⟨hr, ha, by rw [hzc] at hx; exact hx⟩

theorem highNextBlank (i i' : ℕ) :
    bounded i' → nextMain i i' → (rd i).h = .blank → originPt i' := by
  intro _ h hh
  have hz := (hiZcNext h).2 (by rw [hh]; exact Mark.noConfusion)
  exact ⟨h.2.2.1, h.2.1, hz⟩

theorem highNextS (i i' : ℕ) :
    bounded i' → nextMain i i' → (rd i).h = .S → i' = i + 1 ∧ zc i' = zc i + 1 := by
  intro hb h hh
  refine ⟨?_, (hiZcNext h).1 hh⟩
  obtain ⟨-, -, -, h | ⟨h, ha⟩⟩ := h
  · exact h
  · have hn := hiNext (i := i) hb (by omega)
    have hm := (hiStepNonblank hn (by rw [hh]; exact Mark.noConfusion)).1
    rw [hm] at ha
    exact absurd ha Bool.false_ne_true

private theorem hiRunLe {t z y : ℕ} (h : y ≤ z) (hr : SRun t z) : SRun t y :=
  ⟨hr.1, fun k hk ↦ hr.2 k (by omega)⟩

private theorem hiRunAt {t z y : ℕ} (hr : SRun t z) (hy : y < z) :
    isMain (t + y) ∧ (rd (t + y)).h = .S :=
  (hr.2 y hy).2

private theorem hiRunNext {t y : ℕ} (hr : SRun t (y + 1)) (hb : bounded (t + (y + 1))) :
    nextMain (t + y) (t + (y + 1)) := by
  obtain ⟨h1, h2, -⟩ := highSRun t (y + 1) hr hb
  exact ⟨(hiRunAt hr (Nat.lt_succ_self y)).1, h2, h1, Or.inl (by omega)⟩

private theorem hiDecomp {n i : ℕ} (hb : bounded n) (hi : i ≤ n) (hm : isMain i) :
    ∃ t m, i = t + m ∧ SRun t m ∧ zc i = m := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hr := hiSome hb hi
    have horig : zc i = 0 → ∃ t m, i = t + m ∧ SRun t m ∧ zc i = m := fun hz ↦
      ⟨i, 0, rfl, ⟨⟨hr, hm, hz⟩, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩, hz⟩
    by_cases h0 : i = 0
    · exact horig (by subst h0; rfl)
    obtain ⟨j, hj⟩ := hiMainPred hb hi hm h0
    have hj1 := (hiNextLt hj).1
    have hmj : isMain j := hj.1
    rcases hiH hb (show j < n by omega) hmj with hh | hh
    · have hi' := (highNextS j i (hiBnd hb hi) hj hh).1
      have hz := (highNextS j i (hiBnd hb hi) hj hh).2
      obtain ⟨t, m, et, hR, hzj⟩ := ih j hj1 (by omega) hmj
      refine ⟨t, m + 1, by omega, ⟨hR.1, fun k hk ↦ ?_⟩, by omega⟩
      by_cases hk' : k = m
      · subst hk'
        rw [← et]
        exact ⟨hiSome hb (by omega), hmj, hh⟩
      · exact hR.2 k (by omega)
    · exact horig ((hiZcNext hj).2 (by rw [hh]; exact Mark.noConfusion))

private theorem hiPos {s : ℤ} {i n : ℕ} (hb : bounded n) (hi : i ≤ n) (hs : (n : ℤ) + 2 ≤ s) :
    2 ≤ s + cpos i := by
  have h := (coordPos i (hiSome hb hi)).2
  omega

private theorem hiR {n i : ℕ} (hb : bounded n) (hi : i < n) :
    rlen i * 1000000000000 ≤ Mz i ∧ 1 ≤ rlen i ∧ ((rd i).aux = true → 2 ≤ rlen i) := by
  obtain ⟨z, r, hz, hr, hl⟩ := hb i hi
  have e : rd i = z := by
    unfold rd
    rw [hz]
    rfl
  have er : rlen i = r := by
    unfold rlen
    rw [e, hr]
    rfl
  obtain ⟨r', hr', h1, h2⟩ := coordRPos _ _ (hiNext hb hi)
  rw [e, hr] at hr'
  injection hr' with hr'
  subst hr'
  unfold Mz
  rw [er, e]
  rw [e] at h2
  exact ⟨by norm_num at hl; exact hl, h1, h2⟩

private theorem hiQ {n i : ℕ} (hb : bounded n) (hi : i < n) :
    rdQ (rd i) = if (rd i).aux then rlen i else Kz i - 1 + rlen i := by
  obtain ⟨r, hr, -⟩ := coordRPos _ _ (hiNext hb hi)
  have er : rlen i = r := by
    unfold rlen
    rw [hr]
    rfl
  rw [er]
  unfold stR stQ at hr
  unfold rdQ readSegs Kz
  cases hp : parse (rd i).A with
  | none =>
    rw [hp] at hr
    exact absurd hr (by simp)
  | some lu =>
    obtain ⟨l, u⟩ := lu
    rw [hp] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    dsimp only
    split_ifs at hr ⊢ <;> omega

private theorem hiC {n i : ℕ} (hb : bounded n) (hi : i < n) :
    cpos (i + 1) = cpos i + rlen i - stJ (rd (i + 1)) := by
  have h := (coordCStep i (hiSome hb (show i + 1 ≤ n by omega))).2
  rw [h]
  rfl

private theorem hiSize {n i : ℕ} (hb : bounded n) (hi : i ≤ n) (hm : isMain i) :
    239 * Mz i < 1000 * Kz i ∧ 1000 * Kz i < 601 * Mz i ∧
      399 * Mz i < 1000 * Lz i ∧ 10000000000000000000000000000000 < Mz i ∧
      Mz i = Lz i + Kz i ∧ -Lz i ≤ cpos i * 100000000 ∧ cpos i * 100000000 ≤ Lz i := by
  have hbi : bounded i := hiBnd hb hi
  obtain ⟨h1, h2, h3⟩ := lenKRange i hbi hm
  have h4 := lenM i hbi
  have h5 := countCSmall i hbi
  have h6 := hiM i
  norm_num at h4 h5
  have a := le_abs_self (cpos i)
  have b := neg_le_abs (cpos i)
  generalize |cpos i| = u at h5 a b
  refine ⟨h1, h2, h3, h4, h6, ?_, ?_⟩ <;> omega

private theorem hiL {n i : ℕ} (hb : bounded n) (hi : i ≤ n) (hm : isMain i) :
    100000000000000000000000000000 < Lz i := by
  obtain ⟨-, -, h3, h4, -⟩ := hiSize hb hi hm
  omega

theorem highTminus (s : ℤ) (i : ℕ) :
    bounded (i + 1) → isMain i → (rd i).h = .S → (i : ℤ) + 2 ≤ s →
      Tminus s i = 3 * pow2 (s + cpos i + Lz i) := by
  intro hb hm hh hs
  have hn := hiNext hb (Nat.lt_succ_self i)
  have ha := (hiStepNonblank hn (by rw [hh]; exact Mark.noConfusion)).1
  have hp := (hiOkMain (hiNextInv hn).1 hm).1
  have hq := hiQ hb (Nat.lt_succ_self i)
  unfold isMain at hm
  rw [hm, ite_eq_right Bool.false_ne_true] at hq
  have hc := hiC hb (Nat.lt_succ_self i)
  unfold stJ at hc
  rw [ha, ite_eq_right Bool.false_ne_true] at hc
  obtain ⟨hr1, hr2, -⟩ := hiR hb (Nat.lt_succ_self i)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb (Nat.le_succ i) hm
  have hcp := (coordPos i (hiSome hb (Nat.le_succ i))).2
  unfold Tminus topMinus rdL
  rw [hh]
  dsimp only
  have e : (rd i).p - rdQ (rd i) = Lz i - rlen i := by
    unfold Mz Kz at *
    unfold Lz stL
    omega
  rw [e, hc]
  rw [show s + cpos i + Lz i = (Lz i - rlen i) + (s + (cpos i + rlen i - 2)) + 2 by ring,
    hiPowTwo (by omega),
    ← hiPowAdd (a := Lz i - rlen i) (b := s + (cpos i + rlen i - 2)) (by omega) (by omega)]
  ring

private theorem hiShape {s : ℤ} {n i : ℕ} (hb : bounded n) (hi : i ≤ n) (hm : isMain i)
    (h0 : i ≠ 0) (hs : (n : ℤ) + 2 ≤ s) :
    ∃ T, s + cpos i + Lz i - 2 ≤ T ∧ T ≤ s + cpos i + Lz i ∧
      (prevTop s i = pow2 T ∨
        ∃ j E, i = j + 1 ∧ (rd j).aux = true ∧ prevTop s i = pow2 T + E ∧
          -(3 * pow2 (s + cpos j + (rd j).p)) ≤ E ∧ E ≤ 0 ∧
          pow2 (s + cpos j + (rd j).p - 1) ∣ E ∧
          s + cpos j + (rd j).p + 6 ≤ T ∧ 1 ≤ s + cpos j + (rd j).p ∧
          s + cpos i + Lz i - 1 ≤ T) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  simp only [Nat.succ_eq_add_one] at hi hm ⊢
  have hn := hiNext hb (show j < n by omega)
  have hCi := hiPos (s := s) hb hi hs
  unfold isMain at hm
  cases ea : (rd j).aux with
  | true =>
    obtain ⟨k, rfl, hk, hkh⟩ := hiAuxPred hb (show j ≤ n by omega) ea
    have hnk := hiNext hb (show k < n by omega)
    have hok := (hiNextInv hn).1
    obtain ⟨hhj, hp⟩ := hiOkAux hok ea
    have hcase := (hiStepAux hnk ea).2
    obtain ⟨-, hD, β, hβ0, hβ1, hL⟩ := hiStepNonblank hn hhj
    change Lz (k + 1 + 1) = rdD (rd (k + 1)) + 1 + β at hL
    have hq := hiQ hb (show k + 1 < n by omega)
    rw [ea, ite_eq_left rfl] at hq
    have hc := hiC hb (show k + 1 < n by omega)
    unfold stJ at hc
    rw [hm, ite_eq_right Bool.false_ne_true] at hc
    obtain ⟨hr1, -, hr2⟩ := hiR hb (show k + 1 < n by omega)
    have hr3 := hr2 ea
    have hM := lenM (k + 1) (hiBnd hb (show k + 1 ≤ n by omega))
    norm_num at hM
    have hCk := hiPos (s := s) hb (show k + 1 ≤ n by omega) hs
    have hDk : rdD (rd (k + 1)) = Mz (k + 1) + 3 * rlen (k + 1) / 2 + 1 := by
      unfold rdD readD Mz
      unfold rdQ at hq
      rw [hq]
    change (rd (k + 1)).p = Mz (k + 1) - 2 ∨ (rd (k + 1)).p = Mz (k + 1) - 1 at hp
    have hp0 : (rd (k + 1)).p - rlen (k + 1) ≥ 0 := by omega
    have hcp : s + cpos (k + 1 + 1) = s + cpos (k + 1) + rlen (k + 1) - 2 := by omega
    refine ⟨rdD (rd (k + 1)) + 1 + (s + cpos (k + 1 + 1)), by omega, by omega, Or.inr ?_⟩
    have hprev : prevTop s (k + 1 + 1) =
        Tplus s k - Tminus s (k + 1) + Tplus s (k + 1) := by
      change (if (rd (k + 1)).aux then Tplus s k - Tminus s (k + 1) + Tplus s (k + 1)
        else Tplus s (k + 1)) = _
      rw [ea, ite_eq_left rfl]
    have hT2 : Tplus s (k + 1) = pow2 (rdD (rd (k + 1)) + 1 + (s + cpos (k + 1 + 1))) := by
      have h1 : topPlus (rd (k + 1)) (rd (k + 1 + 1)) = pow2 (rdD (rd (k + 1)) + 1) := by
        unfold topPlus
        cases eh : (rd (k + 1)).h with
        | blank => exact absurd eh hhj
        | S => rfl
        | H => rfl
      unfold Tplus
      rw [h1, hiPowAdd (by omega) (by omega)]
    have hY : pow2 ((rd (k + 1)).p - rlen (k + 1)) * pow2 (s + cpos (k + 1 + 1)) =
        pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
      rw [hiPowAdd (by omega) (by omega)]
      congr 1
      omega
    have hX : pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 1) =
        2 * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
      rw [show s + cpos (k + 1) + (rd (k + 1)).p - 1 =
        s + cpos (k + 1) + (rd (k + 1)).p - 2 + 1 by ring, hiPowSucc (by omega)]
    have h4 : pow2 (s + cpos (k + 1) + (rd (k + 1)).p) =
        4 * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
      rw [← hiPowTwo (by omega), sub_add_cancel]
    have hE : ∃ c : ℤ, 1 ≤ c ∧ c ≤ 6 ∧
        Tplus s k - Tminus s (k + 1) =
          -(c * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 1)) := by
      have hTp : Tplus s k = (pow2 (rdD (rd k) - 1) -
          (if rdE (rd k) % 2 = 0 then pow2 (rd (k + 1)).p else 0)) * pow2 (s + cpos (k + 1)) := by
        unfold Tplus topPlus
        rw [hkh]
        dsimp only
        rw [ea, ite_eq_left rfl]
      have hTm : Tminus s (k + 1) = topMinus (rd (k + 1)) * pow2 (s + cpos (k + 1 + 1)) := rfl
      have hql : rdL (rd (k + 1)) = (rd (k + 1)).p - rlen (k + 1) := by
        unfold rdL
        rw [hq]
      rcases hcase with ⟨he, hh, hMD, hpd⟩ | ⟨he, hh, hMD, hpd⟩
      · have hA : pow2 (rdD (rd k) - 1) * pow2 (s + cpos (k + 1)) =
            pow2 (s + cpos (k + 1) + (rdD (rd k) - 1)) := by
          rw [hiPowAdd (by omega) (by omega), add_comm]
        have hB : pow2 (rd (k + 1)).p * pow2 (s + cpos (k + 1)) =
            4 * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
          rw [hiPowAdd (by omega) (by omega), add_comm, h4]
        have hm12 : Tminus s (k + 1) =
            12 * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
          rw [hTm]
          unfold topMinus
          rw [hh]
          dsimp only
          rw [hql, mul_assoc, hY]
        rw [ite_eq_left he, sub_mul, hA, hB] at hTp
        rcases hpd with hpd | hpd
        · refine ⟨4, by omega, by omega, ?_⟩
          have h8 : pow2 (s + cpos (k + 1) + (rdD (rd k) - 1)) =
              8 * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
            rw [← hiPowThree (by omega)]
            congr 1
            omega
          rw [hTp, hm12, h8, hX]
          ring
        · refine ⟨6, by omega, by omega, ?_⟩
          have h8 : pow2 (s + cpos (k + 1) + (rdD (rd k) - 1)) =
              4 * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
            rw [← h4]
            congr 1
            omega
          rw [hTp, hm12, h8, hX]
          ring
      · refine ⟨1, by omega, by omega, ?_⟩
        have hA : pow2 (rdD (rd k) - 1) * pow2 (s + cpos (k + 1)) =
            2 * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
          rw [hiPowAdd (by omega) (by omega), ← hX]
          congr 1
          omega
        have hm4 : Tminus s (k + 1) =
            4 * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 2) := by
          rw [hTm]
          unfold topMinus
          rw [hh]
          dsimp only
          rw [hql, mul_assoc, hY]
        rw [ite_eq_right he, sub_zero, hA] at hTp
        rw [hTp, hm4, hX]
        ring
    obtain ⟨c, hc1, hc6, hE⟩ := hE
    have hpn := hiPowNonneg (s + cpos (k + 1) + (rd (k + 1)).p - 2)
    refine ⟨k + 1, -(c * pow2 (s + cpos (k + 1) + (rd (k + 1)).p - 1)), rfl, ea, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [hprev, hT2, hE]
      ring
    · rw [h4, hX]
      nlinarith
    · rw [hX]
      nlinarith
    · exact dvd_neg.mpr (Dvd.intro_left _ rfl)
    · omega
    · omega
    · omega
  | false =>
    obtain ⟨d, β, hd, hβ0, hβ1, hL, hD⟩ := hiStepMain hn hm
    change Lz (j + 1) = d + 1 + β at hL
    refine ⟨rdD (rd j) + 1 + (s + cpos (j + 1)), by omega, by omega, Or.inl ?_⟩
    have hprev : prevTop s (j + 1) = Tplus s j := by
      change (if (rd j).aux then Tplus s (j - 1) - Tminus s j + Tplus s j else Tplus s j) = _
      rw [ea, ite_eq_right Bool.false_ne_true]
    have h1 : topPlus (rd j) (rd (j + 1)) = pow2 (rdD (rd j) + 1) := by
      unfold topPlus
      cases eh : (rd j).h with
      | blank =>
        dsimp only
        rw [hm, ite_eq_right Bool.false_ne_true]
      | S => rfl
      | H => rfl
    rw [hprev]
    unfold Tplus
    rw [h1, hiPowAdd (by omega) (by omega)]

theorem highGroupValue (s : ℤ) (i : ℕ) :
    bounded i → isMain i → i ≠ 0 → (i : ℤ) + 2 ≤ s →
      pow2 (s + cpos i + Lz i - 2) ≤ prevTop s i ∧
        prevTop s i ≤ pow2 (s + cpos i + Lz i) := by
  intro hb hm h0 hs
  obtain ⟨T, h1, h2, hP | ⟨j, E, -, -, hP, hE1, hE2, -, h6, h7, h8⟩⟩ :=
    hiShape hb le_rfl hm h0 hs
  · rw [hP]
    exact ⟨hiPowLe h1, hiPowLe h2⟩
  · have h3 : pow2 (s + cpos j + (rd j).p + 3) = 8 * pow2 (s + cpos j + (rd j).p) :=
      hiPowThree (by omega)
    have hle : pow2 (s + cpos j + (rd j).p + 3) ≤ pow2 (T - 1) := hiPowLe (by omega)
    have hT : pow2 T = 2 * pow2 (T - 1) := hiPowDouble (by omega)
    have hlo : pow2 (s + cpos i + Lz i - 2) ≤ pow2 (T - 1) := hiPowLe (by omega)
    have hhi : pow2 T ≤ pow2 (s + cpos i + Lz i) := hiPowLe h2
    have hn := hiPowNonneg (s + cpos j + (rd j).p)
    rw [hP]
    exact ⟨by omega, by omega⟩

private theorem hiZsum (f : ℕ → ℤ) (n : ℕ) : zsum f (n + 1) = zsum f n + f n := by
  simp [zsum, List.range_succ]

private def hiTerm (s : ℤ) (m : ℕ) : ℤ :=
  if (rd m).aux then 0 else grp1 s m - headTerm s m

private def hiSg (s : ℤ) (n : ℕ) : ℤ := zsum (hiTerm s) n

private theorem hiSgSucc (s : ℤ) (n : ℕ) : hiSg s (n + 1) = hiSg s n + hiTerm s n :=
  hiZsum _ _

private theorem hiPendSucc (s : ℤ) (k : ℕ) :
    pending s (k + 1) = if (rd (k + 1)).aux then Tplus s k else prevTop s (k + 1) := by
  unfold pending
  rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]

private theorem hiPrevSucc (s : ℤ) (k : ℕ) :
    prevTop s (k + 1) =
      if (rd k).aux then Tplus s (k - 1) - Tminus s k + Tplus s k else Tplus s k := by
  unfold prevTop
  rw [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega]

theorem highGSplit (s : ℤ) (n : ℕ) :
    bounded n → (n : ℤ) + 2 ≤ s →
      Gv s n =
        pending s n
          + zsum (fun m ↦ if (rd m).aux then 0 else grp1 s m - headTerm s m) n := by
  intro hb hs
  change Gv s n = pending s n + hiSg s n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hbn : bounded n := hiBnd hb (Nat.le_succ n)
    have ih := ih hbn (by omega)
    have hG : Gv s (n + 1) = Gv s n + Gstar s n := by
      unfold Gv
      rw [hiZsum]
      ring
    rw [hG, ih, hiSgSucc]
    unfold Gstar hiTerm
    cases ea : (rd n).aux with
    | true =>
      have hm := lenAuxMain n hb ea
      unfold isMain at hm
      obtain ⟨k, rfl, -, -⟩ := hiAuxPred hb (Nat.le_succ n) ea
      have hh : headTerm s (k + 1) = 0 := by
        unfold headTerm
        rw [ea, ite_eq_left rfl]
      have hP : pending s (k + 1) = Tplus s k := by
        rw [hiPendSucc, ea, ite_eq_left rfl]
      have hP' : pending s (k + 1 + 1) =
          Tplus s k - Tminus s (k + 1) + Tplus s (k + 1) := by
        rw [hiPendSucc, hm, ite_eq_right Bool.false_ne_true, hiPrevSucc, ea, ite_eq_left rfl,
          Nat.add_sub_cancel]
      rw [hh, hP, hP', ite_eq_left rfl]
      ring
    | false =>
      have hP' : pending s (n + 1) = Tplus s n := by
        rw [hiPendSucc]
        cases (rd (n + 1)).aux with
        | true => rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true, hiPrevSucc, ea, ite_eq_right Bool.false_ne_true]
      have hP : grp1 s n = pending s n - Tminus s n := by
        have h1 : (if n = 0 then Zs s 0 else prevTop s n) = pending s n := by
          unfold pending
          rw [ea, ite_eq_right Bool.false_ne_true]
        unfold grp1
        rw [h1]
        rcases hiH hb (Nat.lt_succ_self n) ea with hh | hh
        · rw [highTminus s n hb ea hh (by omega), hh]
        · unfold Tminus topMinus
          rw [hh]
          dsimp only
          rw [zero_mul]
      rw [hP, hP', ite_eq_right Bool.false_ne_true]
      ring

private theorem hiGrpEq (s : ℤ) {m : ℕ} (h : isMain m) :
    grp1 s m = pending s m -
      if (rd m).h = .S then 3 * pow2 (s + cpos m + Lz m) else 0 := by
  unfold isMain at h
  unfold grp1 pending
  rw [h, ite_eq_right Bool.false_ne_true]
  cases (rd m).h <;> rfl

private def hiPz (i : ℕ) : ℤ := bpos i - 1 + 3 * rdQ (rd i) / 2

private def hiQz (i : ℕ) : ℤ := hiPz i + Kz i + 2

theorem high26 (m : ℕ) :
    bounded (m + 1) → isMain m →
      let P := bpos m - 1 + 3 * rdQ (rd m) / 2
      let Q := P + Kz m + 2
      |2 * P - 3 * Kz m| * 10 ^ 8 ≤ 2 * Lz m ∧
        |2 * Q - 5 * Kz m| * 10 ^ 8 ≤ 2 * Lz m ∧
        |cpos m| * 10 ^ 8 ≤ Lz m := by
  intro hb hm P Q
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb (Nat.le_succ m) hm
  have hq := hiQ hb (Nat.lt_succ_self m)
  unfold isMain at hm
  rw [hm, ite_eq_right Bool.false_ne_true] at hq
  obtain ⟨hr1, hr2, -⟩ := hiR hb (Nat.lt_succ_self m)
  have hC := countCSmall m (hiBnd hb (Nat.le_succ m))
  norm_num at hC
  have a := le_abs_self (cpos m)
  have b := neg_le_abs (cpos m)
  have hP : P = cpos m + rlen m - 1 + 3 * (Kz m - 1 + rlen m) / 2 := by
    change bpos m - 1 + 3 * rdQ (rd m) / 2 = _
    rw [hq]
    rfl
  have hQ : Q = P + Kz m + 2 := rfl
  generalize P = p at hP hQ ⊢
  generalize Q = q at hQ ⊢
  refine ⟨hiAbsMulLe (by norm_num) ?_ ?_, hiAbsMulLe (by norm_num) ?_ ?_,
    hiAbsMulLe (by norm_num) ?_ ?_⟩ <;> generalize |cpos m| = u at hC a b <;> omega

theorem high26Aux (i : ℕ) :
    bounded (i + 1) → (rd i).aux = true →
      |cpos i + (rd i).p - Lz (i + 1)| * 10 ^ 8 ≤ Lz (i + 1) := by
  intro hb ha
  have hn := hiNext hb (Nat.lt_succ_self i)
  obtain ⟨hh, hp⟩ := hiOkAux (hiNextInv hn).1 ha
  obtain ⟨-, hD, β, hβ0, hβ1, hL⟩ := hiStepNonblank hn hh
  change Lz (i + 1) = rdD (rd i) + 1 + β at hL
  change (rd i).p = Mz i - 2 ∨ (rd i).p = Mz i - 1 at hp
  have hq := hiQ hb (Nat.lt_succ_self i)
  rw [ha, ite_eq_left rfl] at hq
  obtain ⟨hr1, hr2, -⟩ := hiR hb (Nat.lt_succ_self i)
  have hDi : rdD (rd i) = Mz i + 3 * rlen i / 2 + 1 := by
    unfold rdD readD Mz
    unfold rdQ at hq
    rw [hq]
  have hC := countCSmall i (hiBnd hb (Nat.le_succ i))
  norm_num at hC
  have hM := lenM i (hiBnd hb (Nat.le_succ i))
  norm_num at hM
  have a := le_abs_self (cpos i)
  have b := neg_le_abs (cpos i)
  refine hiAbsMulLe (by norm_num) ?_ ?_ <;> generalize |cpos i| = u at hC a b <;> omega

private theorem hi18 {i i' : ℕ} (hb : bounded i') (h : nextMain i i') :
    (-(60 * Mz i) ≤ (2 * Lz i' - (2 * Lz i + 5 * Kz i)) * 1000000000000 ∧
      (2 * Lz i' - (2 * Lz i + 5 * Kz i)) * 1000000000000 ≤ 60 * Mz i) ∧
    ((rd i).h = .S →
      -(120 * Mz i) ≤ (4 * Kz i' - 6 * Lz i) * 1000000000000 ∧
        (4 * Kz i' - 6 * Lz i) * 1000000000000 ≤ 120 * Mz i) ∧
    ((rd i).h ≠ .S →
      -(120 * Mz i) ≤ (4 * Kz i' - 3 * (2 * Lz i + 5 * Kz i)) * 1000000000000 ∧
        (4 * Kz i' - 3 * (2 * Lz i + 5 * Kz i)) * 1000000000000 ≤ 120 * Mz i) := by
  have hl := len18 i i' hb h
  dsimp only at hl
  obtain ⟨h1, h2⟩ := hl
  have e : (10 : ℤ) ^ 12 = 1000000000000 := by norm_num
  rw [e] at h1 h2
  refine ⟨hiAbsElimLe (by norm_num) h1, fun hh ↦ ?_, fun hh ↦ ?_⟩
  · rw [hh] at h2
    dsimp only at h2
    have h3 := hiAbsElimLe (by norm_num) h2
    constructor <;> linarith [h3.1, h3.2]
  · cases hc : (rd i).h with
    | S => exact absurd hc hh
    | blank =>
      rw [hc] at h2
      exact hiAbsElimLe (by norm_num) h2
    | H =>
      rw [hc] at h2
      exact hiAbsElimLe (by norm_num) h2

private theorem hiMono {n i j : ℕ} (hb : bounded n) (hj : j ≤ n) (hij : i ≤ j) (hi : isMain i)
    (hm : isMain j) : Lz i ≤ Lz j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases e : i = j
    · rw [e]
    obtain ⟨j0, h0, hle, hlt⟩ := hiPrev hb hj (show i < j by omega) hi hm
    have hm0 : isMain j0 := h0.1
    have hle0 : Lz i ≤ Lz j0 := ih j0 hlt (by omega) hle hm0
    have h18 := (hi18 (hiBnd hb hj) h0).1
    obtain ⟨s1, s2, s3, s4, s5, -⟩ := hiSize hb (show j0 ≤ n by omega) hm0
    omega

private theorem hiMain {n i : ℕ} (hb : bounded n) (hi : i < n) (hm : isMain i) :
    239 * Mz i < 1000 * Kz i ∧ 1000 * Kz i < 601 * Mz i ∧
      399 * Mz i < 1000 * Lz i ∧ 10000000000000000000000000000000 < Mz i ∧
      Mz i = Lz i + Kz i ∧ (-Lz i ≤ cpos i * 100000000 ∧ cpos i * 100000000 ≤ Lz i) ∧
      (-(2 * Lz i) ≤ (2 * hiPz i - 3 * Kz i) * 100000000 ∧
        (2 * hiPz i - 3 * Kz i) * 100000000 ≤ 2 * Lz i) ∧
      (-(2 * Lz i) ≤ (2 * hiQz i - 5 * Kz i) * 100000000 ∧
        (2 * hiQz i - 5 * Kz i) * 100000000 ≤ 2 * Lz i) ∧
      hiQz i = hiPz i + Kz i + 2 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb (Nat.le_of_lt hi) hm
  have h := high26 i (hiBnd hb hi) hm
  dsimp only at h
  obtain ⟨h1, h2, -⟩ := h
  have e : (10 : ℤ) ^ 8 = 100000000 := by norm_num
  rw [e] at h1 h2
  exact ⟨s1, s2, s3, s4, s5, ⟨s6, s7⟩, hiAbsElimLe (by norm_num) h1,
    hiAbsElimLe (by norm_num) h2, rfl⟩

private theorem hiFar {n i j : ℕ} (hb : bounded n) (hj : j < n) (hij : i < j) (hi : isMain i)
    (hm : isMain j) : 2 * Lz i ≤ hiPz j := by
  obtain ⟨j0, h0, hle, hlt⟩ := hiPrev hb (Nat.le_of_lt hj) hij hi hm
  have hm0 : isMain j0 := h0.1
  have hmono := hiMono hb (show j0 ≤ n by omega) hle hi hm0
  obtain ⟨h18, hS, hB⟩ := hi18 (hiBnd hb (Nat.le_of_lt hj)) h0
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := hiSize hb (show j0 ≤ n by omega) hm0
  obtain ⟨u1, u2, u3, u4, u5, -, u7, -⟩ := hiMain hb hj hm
  rcases hiH hb (show j0 < n by omega) hm0 with hh | hh
  · have := hS hh
    omega
  · have := hB (by rw [hh]; exact Mark.noConfusion)
    omega

private theorem hiPendDiv {s e : ℤ} {n i : ℕ} (hb : bounded n) (hi : i ≤ n) (hm : isMain i)
    (h0 : i ≠ 0) (hs : (n : ℤ) + 2 ≤ s) (he : 0 ≤ e)
    (hle : (e - s) * 10000000 ≤ 9999999 * Lz i) : pow2 e ∣ pending s i := by
  have hp : pending s i = prevTop s i := by
    unfold pending
    unfold isMain at hm
    rw [ite_eq_right h0, hm, ite_eq_right Bool.false_ne_true]
  rw [hp]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb hi hm
  obtain ⟨T, t1, t2, hP | ⟨j, E, hj, ha, hP, -, -, hD, h6, h7, -⟩⟩ := hiShape hb hi hm h0 hs
  · rw [hP]
    exact hiPowDvd he (by omega)
  · have h26 := high26Aux j (hiBnd hb (by omega)) ha
    rw [← hj] at h26
    have e8 : (10 : ℤ) ^ 8 = 100000000 := by norm_num
    rw [e8] at h26
    obtain ⟨g1, g2⟩ := hiAbsElimLe (by norm_num) h26
    have hle' : e ≤ s + cpos j + (rd j).p - 1 := by omega
    rw [hP]
    exact dvd_add (hiPowDvd he (by omega))
      (dvd_trans (hiPowDvd he hle') hD)

private theorem hiAuxpendDiv {s e : ℤ} {n i : ℕ} (hb : bounded n) (hi : i + 1 ≤ n)
    (ha : (rd (i + 1)).aux = true) (hs : (n : ℤ) + 2 ≤ s) (he : 0 ≤ e) (hle : e - s ≤ Lz i) :
    pow2 e ∣ pending s (i + 1) := by
  obtain ⟨k, ek, hm, hh⟩ := hiAuxPred hb hi ha
  obtain rfl : i = k := by omega
  have hn := hiNext hb (show i < n by omega)
  have hcase := (hiStepAux hn ha).2
  have hc := hiC hb (show i < n by omega)
  unfold stJ at hc
  rw [ha, ite_eq_left rfl, sub_zero] at hc
  obtain ⟨hr1, hr2, -⟩ := hiR hb (show i < n by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb (show i ≤ n by omega) hm
  have hq := hiQ hb (show i < n by omega)
  unfold isMain at hm
  rw [hm, ite_eq_right Bool.false_ne_true] at hq
  have hDi : rdD (rd i) = Mz i + 3 * rdQ (rd i) / 2 + 1 := rfl
  have hcs := hiPos (s := s) hb hi hs
  have hP : pending s (i + 1) = Tplus s i := by
    rw [hiPendSucc, ha, ite_eq_left rfl]
  rw [hP]
  unfold Tplus
  by_cases hg : e ≤ s + cpos (i + 1)
  · exact dvd_mul_of_dvd_right (hiPowDvd he hg) _
  have hd : pow2 (e - (s + cpos (i + 1))) ∣ topPlus (rd i) (rd (i + 1)) := by
    unfold topPlus
    rw [hh]
    dsimp only
    rw [ha, ite_eq_left rfl]
    refine dvd_sub (hiPowDvd (by omega) (by omega)) ?_
    rcases hcase with ⟨hev, -, -, hpd⟩ | ⟨hev, -⟩
    · rw [ite_eq_left hev]
      exact hiPowDvd (by omega) (by omega)
    · rw [ite_eq_right hev]
      exact dvd_zero _
  have hsplit : pow2 e = pow2 (e - (s + cpos (i + 1))) * pow2 (s + cpos (i + 1)) := by
    rw [hiPowAdd (by omega) (by omega), sub_add_cancel]
  rw [hsplit]
  exact mul_dvd_mul_right hd _

private theorem hiHead {s : ℤ} {n i : ℕ} (hb : bounded n) (hi : i < n) (hm : isMain i)
    (hs : (n : ℤ) + 2 ≤ s) :
    headTerm s i = pow2 (s + hiQz i) - 3 * pow2 (s + hiPz i) ∧ 0 ≤ s + hiPz i := by
  obtain ⟨s1, s2, s3, s4, s5, -, s7, -⟩ := hiMain hb hi hm
  refine ⟨?_, by omega⟩
  have hr := hiSome hb (show i + 1 ≤ n by omega)
  exact coord13 s i hr hm (by omega)

private theorem hiHeadRange {s : ℤ} {n i : ℕ} (hb : bounded n) (hi : i < n) (hm : isMain i)
    (hs : (n : ℤ) + 2 ≤ s) :
    pow2 (s + hiQz i - 1) ≤ headTerm s i ∧ headTerm s i ≤ pow2 (s + hiQz i) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hiMain hb hi hm
  obtain ⟨hH, hP⟩ := hiHead hb hi hm hs
  have h1 : pow2 (s + hiQz i) = 2 * pow2 (s + hiQz i - 1) := hiPowDouble (by omega)
  have h2 : pow2 (s + hiPz i + 2) ≤ pow2 (s + hiQz i - 1) := hiPowLe (by omega)
  rw [hiPowTwo hP] at h2
  have h3 := hiPowNonneg (s + hiPz i)
  rw [hH]
  exact ⟨by omega, by omega⟩

private theorem hiUp {s e : ℤ} {n b j : ℕ} (hb : bounded n) (hs : (n : ℤ) + 2 ≤ s)
    (hmb : isMain b) (hbj : b ≤ j) (hj1 : 1 ≤ j) (hjn : j ≤ n) (he : 0 ≤ e)
    (hle : (e - s) * 10000000 ≤ 9999999 * Lz b)
    (hP : ∀ i, j ≤ i → i < n → isMain i → e ≤ s + hiPz i) :
    pow2 e ∣ Gv s n - hiSg s j := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hiSize hb (show b ≤ n by omega) hmb
  have hpend : ∀ i, j ≤ i → i ≤ n → isMain i → pow2 e ∣ pending s i := by
    intro i hi hin hm
    have hmono := hiMono hb hin (show b ≤ i by omega) hmb hm
    exact hiPendDiv hb hin hm (by omega) hs he (by omega)
  have hsum : ∀ m, j ≤ m → m ≤ n → pow2 e ∣ hiSg s m - hiSg s j := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      rw [sub_self]
      exact dvd_zero _
    | succ m hm ih =>
      intro hmn
      rw [hiSgSucc, add_sub_right_comm]
      refine dvd_add (ih (by omega)) ?_
      unfold hiTerm
      cases ea : (rd m).aux with
      | true =>
        rw [ite_eq_left rfl]
        exact dvd_zero _
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        have hmono := hiMono hb (show m ≤ n by omega) (show b ≤ m by omega) hmb ea
        obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb (show m ≤ n by omega) ea
        refine dvd_sub ?_ ?_
        · rw [hiGrpEq s ea]
          refine dvd_sub (hpend m hm (by omega) ea) ?_
          split_ifs
          · exact dvd_mul_of_dvd_right (hiPowDvd he (by omega)) _
          · exact dvd_zero _
        · obtain ⟨hH, hP0⟩ := hiHead hb (show m < n by omega) ea hs
          have hQ : hiQz m = hiPz m + Kz m + 2 := rfl
          have hPm := hP m hm (by omega) ea
          have hK : 0 ≤ Kz m := by omega
          rw [hH]
          exact dvd_sub (hiPowDvd he (by omega)) (dvd_mul_of_dvd_right (hiPowDvd he hPm) _)
  rw [highGSplit s n hb hs]
  change pow2 e ∣ pending s n + hiSg s n - hiSg s j
  rw [add_sub_assoc]
  refine dvd_add ?_ (hsum n hjn le_rfl)
  cases ea : (rd n).aux with
  | false => exact hpend n hjn le_rfl ea
  | true =>
    obtain ⟨i, ei, hmi, -⟩ := hiAuxPred hb le_rfl ea
    have hbi : b ≤ i := by
      by_contra hc
      have hbn : b = n := by omega
      unfold isMain at hmb
      rw [hbn, ea] at hmb
      exact Bool.false_ne_true hmb.symm
    have hmono := hiMono hb (show i ≤ n by omega) hbi hmb hmi
    have h := hiAuxpendDiv (s := s) (e := e) hb (show i + 1 ≤ n by omega) (by rw [← ei]; exact ea)
      hs he (by omega)
    rw [← ei] at h
    exact h

private theorem hiUpMain {s e : ℤ} {n j : ℕ} (hb : bounded n) (hs : (n : ℤ) + 2 ≤ s)
    (hm : isMain j) (hj1 : 1 ≤ j) (hjn : j ≤ n) (he : 0 ≤ e)
    (hle : (e - s) * 10000000 ≤ 9999999 * Lz j) (hP : j < n → e ≤ s + hiPz j) :
    pow2 e ∣ Gv s n - hiSg s j := by
  refine hiUp hb hs hm le_rfl hj1 hjn he hle (fun i hi hin hmi ↦ ?_)
  by_cases e' : i = j
  · rw [e']
    exact hP (e' ▸ hin)
  have h := hiFar hb hin (show j < i by omega) hm hmi
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := hiSize hb hjn hm
  omega

private theorem hiLz0 : 4 ≤ Lz 0 := by
  have hb : bounded 0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  obtain ⟨-, -, s3, s4, -⟩ := hiSize hb le_rfl hiMain0
  omega

private theorem hiX0 {s : ℤ} (hs : 2 ≤ s) :
    pow2 (s + cpos 0 + Lz 0 - 4) ≤ Zs s 0 ∧ Zs s 0 ≤ pow2 (s + cpos 0 + Lz 0) := by
  obtain ⟨w, hw, -, -, hL, -⟩ := initReading0
  have e : rd 0 = w := by
    unfold rd
    rw [hw]
    rfl
  have hLz : Lz 0 = L0 := by
    unfold Lz
    rw [e, hL]
  have hC : cpos 0 = 0 := by simp [cpos, posC]
  have h4 := hiLz0
  have hZ : Zs s 0 = pow2 s * stX w := by
    unfold Zs
    rw [e, hC, add_zero]
  obtain ⟨x1, x2⟩ := initX0Range w hw
  rw [← hLz] at x1 x2
  have hs0 : 0 ≤ s := by omega
  have hn := hiPowNonneg s
  rw [hC, add_zero, hZ]
  constructor
  · rw [show s + Lz 0 - 4 = s + (Lz 0 - 4) by ring, ← hiPowAdd hs0 (by omega)]
    exact mul_le_mul_of_nonneg_left x1 hn
  · rw [← hiPowAdd hs0 (by omega)]
    exact mul_le_mul_of_nonneg_left (le_of_lt x2) hn

private theorem hiGrp {s : ℤ} {n m : ℕ} (hb : bounded n) (hm : m ≤ n) (ha : isMain m)
    (hs : (n : ℤ) + 2 ≤ s) :
    4 ≤ s + cpos m + Lz m ∧
      ((rd m).h = .S → -(3 * pow2 (s + cpos m + Lz m)) ≤ grp1 s m ∧
        grp1 s m ≤ -(2 * pow2 (s + cpos m + Lz m))) ∧
      ((rd m).h ≠ .S → pow2 (s + cpos m + Lz m - 4) ≤ grp1 s m ∧
        grp1 s m ≤ pow2 (s + cpos m + Lz m)) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb hm ha
  have hC := hiPos (s := s) hb hm hs
  have hE : 4 ≤ s + cpos m + Lz m := by omega
  have hP : pow2 (s + cpos m + Lz m - 4) ≤ (if m = 0 then Zs s 0 else prevTop s m) ∧
      (if m = 0 then Zs s 0 else prevTop s m) ≤ pow2 (s + cpos m + Lz m) := by
    split_ifs with h0
    · subst h0
      exact hiX0 (by omega)
    · obtain ⟨g1, g2⟩ := highGroupValue s m (hiBnd hb hm) ha h0 (by omega)
      exact ⟨le_trans (hiPowLe (by omega)) g1, g2⟩
  refine ⟨hE, fun hh ↦ ?_, fun hh ↦ ?_⟩
  · have hn := hiPowNonneg (s + cpos m + Lz m - 4)
    unfold grp1
    rw [hh]
    dsimp only
    constructor <;> linarith [hP.1, hP.2]
  · unfold grp1
    cases hc : (rd m).h with
    | S => exact absurd hc hh
    | blank =>
      dsimp only
      rw [sub_zero]
      exact hP
    | H =>
      dsimp only
      rw [sub_zero]
      exact hP

private theorem hiGrpAbs {s : ℤ} {n m : ℕ} (hb : bounded n) (hm : m ≤ n) (ha : isMain m)
    (hs : (n : ℤ) + 2 ≤ s) :
    -(3 * pow2 (s + cpos m + Lz m)) ≤ grp1 s m ∧
      grp1 s m ≤ 3 * pow2 (s + cpos m + Lz m) := by
  obtain ⟨-, hS, hB⟩ := hiGrp hb hm ha hs
  have h1 := hiPowNonneg (s + cpos m + Lz m)
  have h2 := hiPowNonneg (s + cpos m + Lz m - 4)
  by_cases hh : (rd m).h = .S
  · have := hS hh
    omega
  · have := hB hh
    omega

private theorem hiSgSkip (s : ℤ) {j m : ℕ} (h : nextMain j m) : hiSg s m = hiSg s (j + 1) := by
  obtain ⟨-, -, -, h | ⟨h, ha⟩⟩ := h
  · rw [h]
  · rw [h, hiSgSucc s (j + 1)]
    unfold hiTerm
    rw [ha, ite_eq_left rfl, add_zero]

private theorem hiSgMain (s : ℤ) {m : ℕ} (h : isMain m) :
    hiSg s (m + 1) = hiSg s m + grp1 s m - headTerm s m := by
  rw [hiSgSucc]
  unfold hiTerm
  unfold isMain at h
  rw [h, ite_eq_right Bool.false_ne_true]
  ring

private theorem hiSgBound {s : ℤ} {n m : ℕ} (hb : bounded n) (hm : m ≤ n) (ha : isMain m)
    (hs : (n : ℤ) + 2 ≤ s) :
    -pow2 (s + 4 * Lz m / 5) ≤ hiSg s m ∧ hiSg s m ≤ pow2 (s + 4 * Lz m / 5) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases e : m = 0
    · have h0 : hiSg s m = 0 := by
        rw [e]
        rfl
      have := hiPowNonneg (s + 4 * Lz m / 5)
      omega
    obtain ⟨j, hj⟩ := hiMainPred hb hm ha e
    have hj1 := (hiNextLt hj).1
    have haj : isMain j := hj.1
    have ih := ih j hj1 (by omega) haj
    rw [hiSgSkip s hj, hiSgMain s haj]
    have hG := hiGrpAbs hb (show j ≤ n by omega) haj hs
    have hH := hiHeadRange hb (show j < n by omega) haj hs
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hiMain hb (show j < n by omega) haj
    have h18 := (hi18 (hiBnd hb hm) hj).1
    have hC := hiPos (s := s) hb (show j ≤ n by omega) hs
    have h1 : pow2 (s + 4 * Lz j / 5) ≤ pow2 (s + max (cpos j + Lz j) (hiQz j)) :=
      hiPowLe (by omega)
    have h2 : pow2 (s + cpos j + Lz j) ≤ pow2 (s + max (cpos j + Lz j) (hiQz j)) :=
      hiPowLe (by omega)
    have h3 : pow2 (s + hiQz j) ≤ pow2 (s + max (cpos j + Lz j) (hiQz j)) :=
      hiPowLe (by omega)
    have h4 : pow2 (s + max (cpos j + Lz j) (hiQz j) + 3) ≤ pow2 (s + 4 * Lz m / 5) :=
      hiPowLe (by omega)
    have ha0 : 0 ≤ s + max (cpos j + Lz j) (hiQz j) := by omega
    rw [hiPowThree ha0] at h4
    have := hiPowNonneg (s + hiQz j - 1)
    have := hiPowNonneg (s + max (cpos j + Lz j) (hiQz j))
    omega

private theorem hiSgLe {s : ℤ} {n m : ℕ} (hb : bounded n) (hm : m ≤ n) (ha : isMain m)
    (hs : (n : ℤ) + 2 ≤ s) :
    -pow2 (s + cpos m + Lz m - 1) ≤ hiSg s m ∧ hiSg s m ≤ pow2 (s + cpos m + Lz m - 1) := by
  have h := hiSgBound hb hm ha hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb hm ha
  have h1 : pow2 (s + 4 * Lz m / 5) ≤ pow2 (s + cpos m + Lz m - 1) := hiPowLe (by omega)
  omega

private theorem hiRS {s : ℤ} {n m : ℕ} (hb : bounded n) (hm : m < n) (ha : isMain m)
    (hs : (n : ℤ) + 2 ≤ s) (hh : (rd m).h = .S) :
    -(7 * pow2 (s + cpos m + Lz m - 1)) ≤ hiSg s m + grp1 s m ∧
      hiSg s m + grp1 s m ≤ -(3 * pow2 (s + cpos m + Lz m - 1)) := by
  obtain ⟨hE, hS, -⟩ := hiGrp hb (Nat.le_of_lt hm) ha hs
  have hS := hS hh
  have hG := hiSgLe hb (Nat.le_of_lt hm) ha hs
  have h2 : pow2 (s + cpos m + Lz m) = 2 * pow2 (s + cpos m + Lz m - 1) := hiPowDouble (by omega)
  omega

private theorem hiRNext {s v : ℤ} {n m : ℕ} (hb : bounded n) (hm : m < n) (ha : isMain m)
    (hs : (n : ℤ) + 2 ≤ s) (hcase : (rd m).h = .S ∨ cpos m + Lz m + 4 ≤ hiQz m)
    (hv1 : cpos m + Lz m + 3 ≤ v) (hv2 : hiQz m + 1 ≤ v) :
    -pow2 (s + v) < hiSg s (m + 1) ∧ hiSg s (m + 1) < 0 := by
  rw [hiSgMain s ha]
  obtain ⟨hE, -, -⟩ := hiGrp hb (Nat.le_of_lt hm) ha hs
  have hG := hiGrpAbs hb (Nat.le_of_lt hm) ha hs
  have hL := hiSgLe hb (Nat.le_of_lt hm) ha hs
  have hH := hiHeadRange hb hm ha hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hiMain hb hm ha
  have h2 : pow2 (s + cpos m + Lz m) = 2 * pow2 (s + cpos m + Lz m - 1) := hiPowDouble (by omega)
  have hQ0 : 0 ≤ s + hiQz m - 1 := by omega
  have hQp := hiPowPos hQ0
  have h3 : pow2 (s + cpos m + Lz m + 3) ≤ pow2 (s + v) := hiPowLe (by omega)
  rw [hiPowThree (by omega)] at h3
  have h4 : pow2 (s + hiQz m + 1) ≤ pow2 (s + v) := hiPowLe (by omega)
  rw [hiPowSucc (by omega)] at h4
  have hEp : 0 < pow2 (s + cpos m + Lz m - 1) := hiPowPos (by omega)
  refine ⟨by omega, ?_⟩
  rcases hcase with hh | hQ
  · have hR := hiRS hb hm ha hs hh
    omega
  · have h5 : pow2 (s + cpos m + Lz m + 3) ≤ pow2 (s + hiQz m - 1) := hiPowLe (by omega)
    rw [hiPowThree (by omega)] at h5
    omega

private theorem hiBit {s R k : ℤ} {n : ℕ} (hk : 0 ≤ s + k) (h1 : -pow2 (s + k) < R) (h2 : R < 0)
    (hd : pow2 (s + k + 1) ∣ Gv s n - R) : zTestBit (Gv s n) (s + k) = true := by
  have h := highRunNeg R (Gv s n - R) (s + k) (s + k + 1) (s + k) hk h1 h2 hd
    ⟨le_rfl, by omega⟩
  rwa [add_sub_cancel] at h

private theorem hiBitA {s k : ℤ} {n i j : ℕ} (hb : bounded n) (hn : nextMain i j) (hj : j ≤ n)
    (hs : (n : ℤ) + 2 ≤ s) (hcase : (rd i).h = .S ∨ cpos i + Lz i + 4 ≤ hiQz i)
    (h1 : cpos i + Lz i + 3 ≤ k) (h2 : hiQz i + 1 ≤ k)
    (h3 : (k + 1) * 10000000 ≤ 9999999 * Lz j) (h4 : j < n → k + 1 ≤ hiPz j) :
    zTestBit (Gv s n) (s + k) = true := by
  have hij := (hiNextLt hn).1
  have hai : isMain i := hn.1
  have haj : isMain j := hn.2.1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hiMain hb (show i < n by omega) hai
  have hC := hiPos (s := s) hb (show i ≤ n by omega) hs
  have hR := hiRNext (s := s) (v := k) hb (show i < n by omega) hai hs hcase h1 h2
  rw [← hiSgSkip s hn] at hR
  refine hiBit (R := hiSg s j) (by omega) hR.1 hR.2 ?_
  exact hiUpMain hb hs haj (by omega) hj (by omega) (by omega) (fun h ↦ by have := h4 h; omega)

private theorem hiBitB {s k : ℤ} {n m j : ℕ} (hj : m + 1 = j) (hb : bounded n) (hm : m < n)
    (ha : isMain m) (hs : (n : ℤ) + 2 ≤ s) (hh : (rd m).h = .S)
    (h1 : cpos m + Lz m + 3 ≤ k) (h2 : k + 1 ≤ hiPz m)
    (h3 : (k + 1) * 10000000 ≤ 9999999 * Lz j) (h4 : j < n → k + 1 ≤ hiPz j) :
    zTestBit (Gv s n) (s + k) = true := by
  subst hj
  have ha' : isMain (m + 1) :=
    (hiStepNonblank (hiNext hb hm) (by rw [hh]; exact Mark.noConfusion)).1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hiMain hb hm ha
  have hC := hiPos (s := s) hb (Nat.le_of_lt hm) hs
  have hR := hiRS hb hm ha hs hh
  have hE0 : 0 < pow2 (s + cpos m + Lz m - 1) := hiPowPos (by omega)
  have h8 : pow2 (s + cpos m + Lz m - 1 + 3) ≤ pow2 (s + k) := hiPowLe (by omega)
  rw [hiPowThree (by omega)] at h8
  refine hiBit (R := hiSg s m + grp1 s m) (by omega) (by omega) (by omega) ?_
  have hG : Gv s n - (hiSg s m + grp1 s m) =
      (Gv s n - hiSg s (m + 1)) - headTerm s m := by
    rw [hiSgMain s ha]
    ring
  rw [hG]
  refine dvd_sub ?_ ?_
  · exact hiUpMain hb hs ha' (by omega) hm (by omega) (by omega) (fun h ↦ by have := h4 h; omega)
  · obtain ⟨hH, hP⟩ := hiHead hb hm ha hs
    rw [hH]
    exact dvd_sub (hiPowDvd (by omega) (by omega))
      (dvd_mul_of_dvd_right (hiPowDvd (by omega) (by omega)) _)

private theorem hiBitD {s k : ℤ} {n m j : ℕ} (hj : m + 1 = j) (hb : bounded n) (hm : m < n)
    (ha : isMain m) (hs : (n : ℤ) + 2 ≤ s) (hh : (rd m).h = .S)
    (h0 : hiPz m + 3 ≤ cpos m + Lz m) (h1 : cpos m + Lz m + 3 ≤ k) (h2 : k + 1 ≤ hiQz m)
    (h3 : (k + 1) * 10000000 ≤ 9999999 * Lz j) (h4 : j < n → k + 1 ≤ hiPz j) :
    zTestBit (Gv s n) (s + k) = true := by
  subst hj
  have ha' : isMain (m + 1) :=
    (hiStepNonblank (hiNext hb hm) (by rw [hh]; exact Mark.noConfusion)).1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hiMain hb hm ha
  have hC := hiPos (s := s) hb (Nat.le_of_lt hm) hs
  have hR := hiRS hb hm ha hs hh
  obtain ⟨hH, hP⟩ := hiHead hb hm ha hs
  have hE0 : 0 < pow2 (s + cpos m + Lz m - 1) := hiPowPos (by omega)
  have h8 : pow2 (s + cpos m + Lz m - 1 + 3) ≤ pow2 (s + k) := hiPowLe (by omega)
  rw [hiPowThree (by omega)] at h8
  have h9 : pow2 (s + hiPz m + 2) ≤ pow2 (s + cpos m + Lz m - 1) := hiPowLe (by omega)
  rw [hiPowTwo hP] at h9
  have h10 := hiPowNonneg (s + hiPz m)
  refine hiBit (R := hiSg s m + grp1 s m + 3 * pow2 (s + hiPz m)) (by omega) (by omega)
    (by omega) ?_
  have hG : Gv s n - (hiSg s m + grp1 s m + 3 * pow2 (s + hiPz m)) =
      (Gv s n - hiSg s (m + 1)) - pow2 (s + hiQz m) := by
    rw [hiSgMain s ha, hH]
    ring
  rw [hG]
  refine dvd_sub ?_ (hiPowDvd (by omega) (by omega))
  exact hiUpMain hb hs ha' (by omega) hm (by omega) (by omega) (fun h ↦ by have := h4 h; omega)

theorem highOriginK (t : ℕ) :
    bounded t → originPt t → |2 * Kz t - 3 * Lz t| * 10 ^ 9 < 2 * Lz t := by
  intro hb ⟨_, hm, hz⟩
  have e9 : (10 : ℤ) ^ 9 = 1000000000 := by norm_num
  rw [e9]
  by_cases e : t = 0
  · subst e
    obtain ⟨w, hw, -, -, hL, hK⟩ := initReading0
    have er : rd 0 = w := by
      unfold rd
      rw [hw]
      rfl
    unfold Kz Lz
    rw [er, hL, hK]
    unfold L0 K0
    norm_num
  obtain ⟨j, hj⟩ := hiMainPred hb le_rfl hm e
  have hj1 := (hiNextLt hj).1
  have haj : isMain j := hj.1
  obtain ⟨h18, -, hB⟩ := hi18 hb hj
  have hne : (rd j).h ≠ .S := by
    intro he
    have := (hiZcNext hj).1 he
    omega
  have hB := hB hne
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := hiSize hb (Nat.le_of_lt hj1) haj
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := hiSize hb le_rfl hm
  exact hiAbsMulLt (by norm_num) (by omega) (by omega)

private theorem hiTab0 : tab 0 = (256, 384) := rfl

private theorem hiTab1 : tab 1 = (1216, 384) := rfl

private theorem hiTab2 : tab 2 = (2176, 1824) := rfl

private theorem hiTab3 : tab 3 = (6736, 3264) := rfl

private theorem hiTab4 : tab 4 = (14896, 10104) := rfl

private theorem hiTab5 : tab 5 = (40156, 22344) := rfl

private theorem hiTab6 : tab 6 = (96016, 60234) := rfl

private def hiApp (t y : ℕ) (a b : ℤ) : Prop :=
  (-(a * 256 * Lz t) ≤ (256 * Lz (t + y) - (tab y).1 * Lz t) * 1000000000 ∧
    (256 * Lz (t + y) - (tab y).1 * Lz t) * 1000000000 ≤ a * 256 * Lz t) ∧
  (-(b * 256 * Lz t) ≤ (256 * Kz (t + y) - (tab y).2 * Lz t) * 1000000000 ∧
    (256 * Kz (t + y) - (tab y).2 * Lz t) * 1000000000 ≤ b * 256 * Lz t)

private theorem hiAppBound {t y : ℕ} (hR : SRun t y) (hy : y ≤ 6) (hb : bounded (t + y)) :
    hiApp t y 23000 16000 := by
  have hmt : isMain t := hR.1.2.1
  have hbt : bounded t := hiBnd hb (by omega)
  have hX := hiL hbt le_rfl hmt
  have st : ∀ j, j < y →
      (-(60 * (Lz (t + j) + Kz (t + j))) ≤
          (2 * Lz (t + (j + 1)) - (2 * Lz (t + j) + 5 * Kz (t + j))) * 1000000000000 ∧
        (2 * Lz (t + (j + 1)) - (2 * Lz (t + j) + 5 * Kz (t + j))) * 1000000000000 ≤
          60 * (Lz (t + j) + Kz (t + j))) ∧
      (-(120 * (Lz (t + j) + Kz (t + j))) ≤
          (4 * Kz (t + (j + 1)) - 6 * Lz (t + j)) * 1000000000000 ∧
        (4 * Kz (t + (j + 1)) - 6 * Lz (t + j)) * 1000000000000 ≤
          120 * (Lz (t + j) + Kz (t + j))) := by
    intro j hj
    have hbj : bounded (t + (j + 1)) := hiBnd hb (by omega)
    have hn := hiRunNext (hiRunLe (show j + 1 ≤ y by omega) hR) hbj
    have h := hi18 hbj hn
    rw [hiM] at h
    exact ⟨h.1, h.2.1 (hiRunAt hR hj).2⟩
  have h0 : (-(0 * 256 * Lz t) ≤ (256 * Lz (t + 0) - 256 * Lz t) * 1000000000 ∧
        (256 * Lz (t + 0) - 256 * Lz t) * 1000000000 ≤ 0 * 256 * Lz t) ∧
      (-(10 * 256 * Lz t) ≤ (256 * Kz (t + 0) - 384 * Lz t) * 1000000000 ∧
        (256 * Kz (t + 0) - 384 * Lz t) * 1000000000 ≤ 10 * 256 * Lz t) := by
    have hK := highOriginK t hbt hR.1
    have e9 : (10 : ℤ) ^ 9 = 1000000000 := by norm_num
    rw [e9] at hK
    obtain ⟨k1, k2⟩ := hiAbsElimLt (by norm_num) hK
    rw [Nat.add_zero]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have h1 : 1 ≤ y →
      (-(100 * 256 * Lz t) ≤ (256 * Lz (t + 1) - 1216 * Lz t) * 1000000000 ∧
        (256 * Lz (t + 1) - 1216 * Lz t) * 1000000000 ≤ 100 * 256 * Lz t) ∧
      (-(100 * 256 * Lz t) ≤ (256 * Kz (t + 1) - 384 * Lz t) * 1000000000 ∧
        (256 * Kz (t + 1) - 384 * Lz t) * 1000000000 ≤ 100 * 256 * Lz t) := by
    intro h
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := h0
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := st 0 (by omega)
    simp only [Nat.zero_add] at q1 q2 q3 q4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h2 : 2 ≤ y →
      (-(400 * 256 * Lz t) ≤ (256 * Lz (t + 2) - 2176 * Lz t) * 1000000000 ∧
        (256 * Lz (t + 2) - 2176 * Lz t) * 1000000000 ≤ 400 * 256 * Lz t) ∧
      (-(200 * 256 * Lz t) ≤ (256 * Kz (t + 2) - 1824 * Lz t) * 1000000000 ∧
        (256 * Kz (t + 2) - 1824 * Lz t) * 1000000000 ≤ 200 * 256 * Lz t) := by
    intro h
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := h1 (by omega)
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := st 1 (by omega)
    simp only [Nat.reduceAdd] at q1 q2 q3 q4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h3 : 3 ≤ y →
      (-(1000 * 256 * Lz t) ≤ (256 * Lz (t + 3) - 6736 * Lz t) * 1000000000 ∧
        (256 * Lz (t + 3) - 6736 * Lz t) * 1000000000 ≤ 1000 * 256 * Lz t) ∧
      (-(700 * 256 * Lz t) ≤ (256 * Kz (t + 3) - 3264 * Lz t) * 1000000000 ∧
        (256 * Kz (t + 3) - 3264 * Lz t) * 1000000000 ≤ 700 * 256 * Lz t) := by
    intro h
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := h2 (by omega)
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := st 2 (by omega)
    simp only [Nat.reduceAdd] at q1 q2 q3 q4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h4 : 4 ≤ y →
      (-(3000 * 256 * Lz t) ≤ (256 * Lz (t + 4) - 14896 * Lz t) * 1000000000 ∧
        (256 * Lz (t + 4) - 14896 * Lz t) * 1000000000 ≤ 3000 * 256 * Lz t) ∧
      (-(2000 * 256 * Lz t) ≤ (256 * Kz (t + 4) - 10104 * Lz t) * 1000000000 ∧
        (256 * Kz (t + 4) - 10104 * Lz t) * 1000000000 ≤ 2000 * 256 * Lz t) := by
    intro h
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := h3 (by omega)
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := st 3 (by omega)
    simp only [Nat.reduceAdd] at q1 q2 q3 q4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h5 : 5 ≤ y →
      (-(10000 * 256 * Lz t) ≤ (256 * Lz (t + 5) - 40156 * Lz t) * 1000000000 ∧
        (256 * Lz (t + 5) - 40156 * Lz t) * 1000000000 ≤ 10000 * 256 * Lz t) ∧
      (-(5000 * 256 * Lz t) ≤ (256 * Kz (t + 5) - 22344 * Lz t) * 1000000000 ∧
        (256 * Kz (t + 5) - 22344 * Lz t) * 1000000000 ≤ 5000 * 256 * Lz t) := by
    intro h
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := h4 (by omega)
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := st 4 (by omega)
    simp only [Nat.reduceAdd] at q1 q2 q3 q4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h6 : 6 ≤ y →
      (-(23000 * 256 * Lz t) ≤ (256 * Lz (t + 6) - 96016 * Lz t) * 1000000000 ∧
        (256 * Lz (t + 6) - 96016 * Lz t) * 1000000000 ≤ 23000 * 256 * Lz t) ∧
      (-(16000 * 256 * Lz t) ≤ (256 * Kz (t + 6) - 60234 * Lz t) * 1000000000 ∧
        (256 * Kz (t + 6) - 60234 * Lz t) * 1000000000 ≤ 16000 * 256 * Lz t) := by
    intro h
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := h5 (by omega)
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := st 5 (by omega)
    simp only [Nat.reduceAdd] at q1 q2 q3 q4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have weak : ∀ j (l k a b : ℤ), tab j = (l, k) → a ≤ 23000 → b ≤ 16000 →
      (-(a * 256 * Lz t) ≤ (256 * Lz (t + j) - l * Lz t) * 1000000000 ∧
        (256 * Lz (t + j) - l * Lz t) * 1000000000 ≤ a * 256 * Lz t) ∧
      (-(b * 256 * Lz t) ≤ (256 * Kz (t + j) - k * Lz t) * 1000000000 ∧
        (256 * Kz (t + j) - k * Lz t) * 1000000000 ≤ b * 256 * Lz t) →
      hiApp t j 23000 16000 := by
    intro j l k a b e ha hb' ⟨⟨p1, p2⟩, p3, p4⟩
    unfold hiApp
    rw [e]
    have m1 : a * Lz t ≤ 23000 * Lz t := mul_le_mul_of_nonneg_right ha (by omega)
    have m2 : b * Lz t ≤ 16000 * Lz t := mul_le_mul_of_nonneg_right hb' (by omega)
    dsimp only
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  interval_cases y
  · exact weak 0 _ _ _ _ hiTab0 (by norm_num) (by norm_num) h0
  · exact weak 1 _ _ _ _ hiTab1 (by norm_num) (by norm_num) (h1 le_rfl)
  · exact weak 2 _ _ _ _ hiTab2 (by norm_num) (by norm_num) (h2 le_rfl)
  · exact weak 3 _ _ _ _ hiTab3 (by norm_num) (by norm_num) (h3 le_rfl)
  · exact weak 4 _ _ _ _ hiTab4 (by norm_num) (by norm_num) (h4 le_rfl)
  · exact weak 5 _ _ _ _ hiTab5 (by norm_num) (by norm_num) (h5 le_rfl)
  · exact weak 6 _ _ _ _ hiTab6 (by norm_num) (by norm_num) (h6 le_rfl)

theorem high27 (t z : ℕ) :
    SRun t z → z ≤ 6 → bounded (t + z) →
      |512 * Lz (t + z) - tL z * Lz t| * 10000 < 512 * Lz t ∧
        |768 * Kz (t + z) - tA z * Lz t| * 10000 < 512 * Lz t ∧
        |1280 * Kz (t + z) - tC z * Lz t| * 10000 < 512 * Lz t := by
  intro hR hz hb
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hiAppBound hR hz hb
  have hmt : isMain t := hR.1.2.1
  have hX := hiL (hiBnd hb (Nat.le_add_right t z)) le_rfl hmt
  have e1 : tL z * Lz t = 2 * ((tab z).1 * Lz t) := by
    unfold tL
    ring
  have e2 : tA z * Lz t = 3 * ((tab z).2 * Lz t) := by
    unfold tA
    ring
  have e3 : tC z * Lz t = 5 * ((tab z).2 * Lz t) := by
    unfold tC
    ring
  rw [sub_mul] at a1 a2 b1 b2
  rw [e1, e2, e3]
  generalize (tab z).1 * Lz t = U at a1 a2 ⊢
  generalize (tab z).2 * Lz t = V at b1 b2 ⊢
  refine ⟨hiAbsMulLt (by norm_num) ?_ ?_, hiAbsMulLt (by norm_num) ?_ ?_,
    hiAbsMulLt (by norm_num) ?_ ?_⟩ <;> linarith

theorem high27Next (t z i' : ℕ) :
    SRun t z → z ≤ 5 → nextMain (t + z) i' → bounded i' →
      |512 * Lz i' - tL (z + 1) * Lz t| * 10000 < 512 * Lz t := by
  intro hR hz hn hb
  have hlt := (hiNextLt hn).1
  have hbz : bounded (t + z) := hiBnd hb (Nat.le_of_lt hlt)
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hiAppBound hR (by omega) hbz
  have hmt : isMain t := hR.1.2.1
  have hX := hiL hb (show t ≤ i' by omega) hmt
  obtain ⟨h18a, h18b⟩ := (hi18 hb hn).1
  rw [hiM] at h18a h18b
  have e1 : tL (z + 1) * Lz t = 2 * ((tab z).1 * Lz t) + 5 * ((tab z).2 * Lz t) := by
    have h : tL (z + 1) = 2 * (tab z).1 + 5 * (tab z).2 := by
      interval_cases z <;> rfl
    rw [h]
    ring
  rw [sub_mul] at a1 a2 b1 b2
  rw [e1]
  have hl : (tab z).1 ≤ 100000 ∧ (tab z).2 ≤ 100000 := by
    interval_cases z
    · rw [hiTab0]
      norm_num
    · rw [hiTab1]
      norm_num
    · rw [hiTab2]
      norm_num
    · rw [hiTab3]
      norm_num
    · rw [hiTab4]
      norm_num
    · rw [hiTab5]
      norm_num
  have hU : (tab z).1 * Lz t ≤ 100000 * Lz t := mul_le_mul_of_nonneg_right hl.1 (by omega)
  have hV : (tab z).2 * Lz t ≤ 100000 * Lz t := mul_le_mul_of_nonneg_right hl.2 (by omega)
  generalize (tab z).1 * Lz t = U at a1 a2 hU ⊢
  generalize (tab z).2 * Lz t = V at b1 b2 hV ⊢
  refine hiAbsMulLt (by norm_num) ?_ ?_ <;> linarith

private theorem hiLam (z : ℕ) (hz : 5 ≤ z) :
    357 * lamDen z ≤ 1000 * lamNum z ∧ 1000 * lamNum z ≤ 390 * lamDen z := by
  induction z, hz using Nat.le_induction with
  | base => norm_num [lamDen, lamNum]
  | succ z _ ih =>
    have ed : lamDen (z + 1) = 5 * lamDen z := by
      unfold lamDen
      rw [pow_succ, mul_comm]
    have en : lamNum (z + 1) = 3 * (lamDen z - lamNum z) := rfl
    rw [ed, en]
    omega

private theorem hiLamAll (z : ℕ) :
    240 * lamDen z ≤ 1000 * lamNum z ∧ 1000 * lamNum z ≤ 600 * lamDen z := by
  match z with
  | 0 => norm_num [lamDen, lamNum]
  | 1 => norm_num [lamDen, lamNum]
  | z + 2 =>
    obtain ⟨h1, h2⟩ := len16 (z + 2) (by omega)
    have h3 : 0 < lamDen (z + 2) := by
      unfold lamDen
      positivity
    omega

private theorem hiRatio {n i : ℕ} {a c : ℤ} (hb : bounded n) (hi : i ≤ n) (hm : isMain i)
    (h1 : a * lamDen (zc i) ≤ 1000 * lamNum (zc i))
    (h2 : 1000 * lamNum (zc i) ≤ c * lamDen (zc i)) :
    (a * 1000000 - 1) * Mz i ≤ Kz i * 1000000000 ∧
      Kz i * 1000000000 ≤ (c * 1000000 + 1) * Mz i := by
  have h := len17Ratio i (hiBnd hb hi) hm
  have e9 : (10 : ℤ) ^ 9 = 1000000000 := by norm_num
  rw [e9] at h
  obtain ⟨g1, g2⟩ := hiAbsElimLt (by norm_num) h
  obtain ⟨-, -, -, s4, -⟩ := hiSize hb hi hm
  have hd : 0 < lamDen (zc i) := by
    unfold lamDen
    positivity
  have hM : 0 ≤ Mz i := by omega
  have a1 := mul_le_mul_of_nonneg_right h1 hM
  have a2 := mul_le_mul_of_nonneg_right h2 hM
  constructor
  · refine le_of_mul_le_mul_right ?_ hd
    linarith
  · refine le_of_mul_le_mul_right ?_ hd
    linarith

theorem high28 (t z : ℕ) :
    SRun t z → 6 ≤ z → bounded (t + z) →
      55 * Lz (t + z) < 100 * Kz (t + z) ∧
        100 * Kz (t + z) < 65 * Lz (t + z) ∧
        250 * Kz (t + z - 1) < 63 * Lz (t + z) := by
  intro hR hz hb
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
  obtain ⟨-, hm, hzc⟩ := highSRun t (y + 1) hR hb
  have hRy : SRun t y := hiRunLe (Nat.le_succ y) hR
  have hby : bounded (t + y) := hiBnd hb (by omega)
  obtain ⟨-, hmy, hzy⟩ := highSRun t y hRy hby
  have l1 := hiLam (y + 1) (by omega)
  have l2 := hiLam y (by omega)
  have q1 := hiRatio (a := 357) (c := 390) hb le_rfl hm (by rw [hzc]; exact l1.1)
    (by rw [hzc]; exact l1.2)
  have q2 := hiRatio (a := 357) (c := 390) hb (show t + y ≤ t + (y + 1) by omega) hmy
    (by rw [hzy]; exact l2.1) (by rw [hzy]; exact l2.2)
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := hiSize hb le_rfl hm
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := hiSize hb (show t + y ≤ t + (y + 1) by omega) hmy
  have h18 := (hi18 hb (hiRunNext hR hb)).1
  rw [show t + (y + 1) - 1 = t + y by omega]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem high28Next (t z i' : ℕ) :
    SRun t z → 6 ≤ z → nextMain (t + z) i' → bounded i' →
      2374 * Lz (t + z) < 1000 * Lz i' ∧ 1000 * Lz i' < 2626 * Lz (t + z) := by
  intro hR hz hn hb
  have hlt := (hiNextLt hn).1
  obtain ⟨h1, h2, -⟩ := high28 t z hR hz (hiBnd hb (Nat.le_of_lt hlt))
  have hm : isMain (t + z) := hn.1
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := hiSize hb (Nat.le_of_lt hlt) hm
  have h18 := (hi18 hb hn).1
  exact ⟨by omega, by omega⟩

private theorem hiBn {t n : ℕ} {e M0 L : ℤ} (hM : 10000000000000000000000000000000 < M0)
    (h : 2 ^ t * M0 ≤ 10 * e) (hn : n ≤ t + 106) (hL : 399 * e < 1000 * L) :
    Bn n * 10 ^ 16 < L := by
  have h2 : pow2 (max 0 ((n : ℤ) - 100)) ≤ pow2 ((t : ℤ) + 6) := hiPowLe (by omega)
  have h64 : pow2 ((t : ℤ) + 6) = 64 * 2 ^ t := by
    rw [hiPowOf (by omega), show ((t : ℤ) + 6).toNat = t + 6 by omega, pow_add, mul_comm]
    norm_num
  rw [h64] at h2
  have hp : (0 : ℤ) < 2 ^ t := by positivity
  have h3 : (2 : ℤ) ^ t * 10000000000000000000000000000000 ≤ 2 ^ t * M0 :=
    mul_le_mul_of_nonneg_left (le_of_lt hM) (le_of_lt hp)
  have e8 : (10 : ℤ) ^ 8 = 100000000 := by norm_num
  have e16 : (10 : ℤ) ^ 16 = 10000000000000000 := by norm_num
  unfold Bn
  rw [e8, e16]
  generalize (2 : ℤ) ^ t = p at h h2 h3 hp
  omega

private theorem hiBounded0 : bounded 0 := fun i hi ↦ absurd hi (Nat.not_lt_zero i)

private theorem hiGrow {t : ℕ} (hb : bounded t) :
    10000000000000000000000000000000 < Mz 0 ∧ 2 ^ t * Mz 0 ≤ 10 * Mz t := by
  have h21 := len21 0 t (by rwa [Nat.zero_add])
  rw [Nat.zero_add] at h21
  have h0 := lenM 0 hiBounded0
  norm_num at h0
  exact ⟨h0, h21⟩

theorem high29 (t n : ℕ) :
    originPt t → t ≤ n → n ≤ t + 106 → bounded n → Bn n * 10 ^ 16 < Lz t := by
  intro ⟨_, hm, _⟩ htn hn hb
  have hbt : bounded t := hiBnd hb htn
  obtain ⟨h0, h21⟩ := hiGrow hbt
  obtain ⟨-, -, s3, -⟩ := hiSize hbt le_rfl hm
  exact hiBn h0 h21 hn s3

theorem high29Long (t z n : ℕ) :
    SRun t z → 6 ≤ z → t + z ≤ n → n ≤ t + z + 101 → bounded n →
      Bn n * 10 ^ 16 < Lz (t + z) := by
  intro hR _ htn hn hb
  have hbt : bounded (t + z) := hiBnd hb htn
  obtain ⟨-, hm, -⟩ := highSRun t z hR hbt
  obtain ⟨h0, h21⟩ := hiGrow hbt
  obtain ⟨-, -, s3, -⟩ := hiSize hbt le_rfl hm
  exact hiBn h0 h21 (by omega) s3

private theorem hiRound {t y n : ℕ} {l k : ℤ} (e : tab y = (l, k)) (hR : SRun t y) (hy : y ≤ 6)
    (hb : bounded n) (hlt : t + y < n) :
    ((-(23000 * 256 * Lz t) ≤ (256 * Lz (t + y) - l * Lz t) * 1000000000 ∧
      (256 * Lz (t + y) - l * Lz t) * 1000000000 ≤ 23000 * 256 * Lz t) ∧
    (-(16000 * 256 * Lz t) ≤ (256 * Kz (t + y) - k * Lz t) * 1000000000 ∧
      (256 * Kz (t + y) - k * Lz t) * 1000000000 ≤ 16000 * 256 * Lz t)) ∧
    isMain (t + y) ∧ 100000000000000000000000000000 < Lz (t + y) ∧
    (-Lz (t + y) ≤ cpos (t + y) * 100000000 ∧ cpos (t + y) * 100000000 ≤ Lz (t + y)) ∧
    (-(2 * Lz (t + y)) ≤ (2 * hiPz (t + y) - 3 * Kz (t + y)) * 100000000 ∧
      (2 * hiPz (t + y) - 3 * Kz (t + y)) * 100000000 ≤ 2 * Lz (t + y)) ∧
    (-(2 * Lz (t + y)) ≤ (2 * hiQz (t + y) - 5 * Kz (t + y)) * 100000000 ∧
      (2 * hiQz (t + y) - 5 * Kz (t + y)) * 100000000 ≤ 2 * Lz (t + y)) ∧
    hiQz (t + y) = hiPz (t + y) + Kz (t + y) + 2 := by
  have hby : bounded (t + y) := hiBnd hb (Nat.le_of_lt hlt)
  have hm := (highSRun t y hR hby).2.1
  have ha := hiAppBound hR hy hby
  unfold hiApp at ha
  rw [e] at ha
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4⟩ := hiMain hb hlt hm
  exact ⟨ha, hm, hiL hb (Nat.le_of_lt hlt) hm, h1, h2, h3, h4⟩

private theorem hiEnd {t y n : ℕ} {l k : ℤ} (e : tab y = (l, k)) (hR : SRun t y) (hy : y ≤ 6)
    (hb : bounded n) (hle : t + y ≤ n) :
    ((-(23000 * 256 * Lz t) ≤ (256 * Lz (t + y) - l * Lz t) * 1000000000 ∧
      (256 * Lz (t + y) - l * Lz t) * 1000000000 ≤ 23000 * 256 * Lz t) ∧
    (-(16000 * 256 * Lz t) ≤ (256 * Kz (t + y) - k * Lz t) * 1000000000 ∧
      (256 * Kz (t + y) - k * Lz t) * 1000000000 ≤ 16000 * 256 * Lz t)) ∧
    100000000000000000000000000000 < Lz (t + y) := by
  have hby : bounded (t + y) := hiBnd hb hle
  have hm := (highSRun t y hR hby).2.1
  have ha := hiAppBound hR hy hby
  unfold hiApp at ha
  rw [e] at ha
  exact ⟨ha, hiL hb hle hm⟩

private theorem hiRun1 {s : ℤ} {n t : ℕ} (hR : SRun t 1) (hn : t + 1 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tL 0) (tA 0) := by
  intro k k1 k2
  change (512 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (1152 * 10000 - 1024) * Lz t at k2
  have hR0 : SRun t 0 := hiRunLe (Nat.zero_le 1) hR
  obtain ⟨hm, hh⟩ := hiRunAt hR (show 0 < 1 by norm_num)
  rw [Nat.add_zero] at hm hh
  have r0 := hiRound hiTab0 hR0 (by omega) hb (show t + 0 < n by omega)
  rw [Nat.add_zero] at r0
  obtain ⟨⟨⟨-, -⟩, b1, b2⟩, -, L0', ⟨c1, c2⟩, ⟨p1, p2⟩, -, -⟩ := r0
  obtain ⟨⟨⟨a1, a2⟩, -⟩, L1'⟩ := hiEnd hiTab1 hR (by omega) hb hn
  refine hiBitB (m := t) rfl hb (by omega) hm hs hh (by linarith) (by linarith) (by linarith)
    (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab1 hR (by omega) hb h
  linarith

private theorem hiRun3 {s : ℤ} {n t : ℕ} (hR : SRun t 2) (hn : t + 2 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tL 1) (tL 2) := by
  intro k k1 k2
  change (2432 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (4352 * 10000 - 1024) * Lz t at k2
  have hR1 : SRun t 1 := hiRunLe (Nat.le_succ 1) hR
  have hh := (hiRunAt hR (show 1 < 2 by norm_num)).2
  have hx : nextMain (t + 1) (t + 2) := hiRunNext hR (hiBnd hb hn)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L1', ⟨c1, c2⟩, -, ⟨q1, q2⟩, -⟩ :=
    hiRound hiTab1 hR1 (by omega) hb (show t + 1 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L2'⟩ := hiEnd hiTab2 hR (by omega) hb hn
  refine hiBitA hb hx hn hs (Or.inl hh) (by linarith) (by linarith) (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab2 hR (by omega) hb h
  linarith

private theorem hiRun4 {s : ℤ} {n t : ℕ} (hR : SRun t 3) (hn : t + 3 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tL 2) (tA 2) := by
  intro k k1 k2
  change (4352 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (5472 * 10000 - 1024) * Lz t at k2
  have hR2 : SRun t 2 := hiRunLe (Nat.le_succ 2) hR
  obtain ⟨hm, hh⟩ := hiRunAt hR (show 2 < 3 by norm_num)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L2', ⟨c1, c2⟩, ⟨p1, p2⟩, -, -⟩ :=
    hiRound hiTab2 hR2 (by omega) hb (show t + 2 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L3'⟩ := hiEnd hiTab3 hR (by omega) hb hn
  refine hiBitB (m := t + 2) (j := t + 3) rfl hb (by omega) hm hs hh (by linarith) (by linarith)
    (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab3 hR (by omega) hb h
  linarith

private theorem hiRun5 {s : ℤ} {n t : ℕ} (hR : SRun t 3) (hn : t + 3 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tC 2) (tA 3) := by
  intro k k1 k2
  change (9120 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (9792 * 10000 - 1024) * Lz t at k2
  have hR2 : SRun t 2 := hiRunLe (Nat.le_succ 2) hR
  have hh := (hiRunAt hR (show 2 < 3 by norm_num)).2
  have hx : nextMain (t + 2) (t + 3) := hiRunNext hR (hiBnd hb hn)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L2', ⟨c1, c2⟩, -, ⟨q1, q2⟩, -⟩ :=
    hiRound hiTab2 hR2 (by omega) hb (show t + 2 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L3'⟩ := hiEnd hiTab3 hR (by omega) hb hn
  refine hiBitA hb hx hn hs (Or.inl hh) (by linarith) (by linarith) (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab3 hR (by omega) hb h
  linarith

private theorem hiRun6 {s : ℤ} {n t : ℕ} (hR : SRun t 4) (hn : t + 4 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tL 3) (tC 3) := by
  intro k k1 k2
  change (13472 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (16320 * 10000 - 1024) * Lz t at k2
  have hR3 : SRun t 3 := hiRunLe (Nat.le_succ 3) hR
  obtain ⟨hm, hh⟩ := hiRunAt hR (show 3 < 4 by norm_num)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L3', ⟨c1, c2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩, -⟩ :=
    hiRound hiTab3 hR3 (by omega) hb (show t + 3 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L4'⟩ := hiEnd hiTab4 hR (by omega) hb hn
  refine hiBitD (m := t + 3) (j := t + 4) rfl hb (by omega) hm hs hh (by linarith) (by linarith)
    (by linarith) (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab4 hR (by omega) hb h
  linarith

private theorem hiRun7 {s : ℤ} {n t : ℕ} (hR : SRun t 4) (hn : t + 4 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tC 3) (tL 4) := by
  intro k k1 k2
  change (16320 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (29792 * 10000 - 1024) * Lz t at k2
  have hR3 : SRun t 3 := hiRunLe (Nat.le_succ 3) hR
  have hh := (hiRunAt hR (show 3 < 4 by norm_num)).2
  have hx : nextMain (t + 3) (t + 4) := hiRunNext hR (hiBnd hb hn)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L3', ⟨c1, c2⟩, -, ⟨q1, q2⟩, -⟩ :=
    hiRound hiTab3 hR3 (by omega) hb (show t + 3 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L4'⟩ := hiEnd hiTab4 hR (by omega) hb hn
  refine hiBitA hb hx hn hs (Or.inl hh) (by linarith) (by linarith) (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab4 hR (by omega) hb h
  linarith

private theorem hiRun8 {s : ℤ} {n t : ℕ} (hR : SRun t 5) (hn : t + 5 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tL 4) (tA 4) := by
  intro k k1 k2
  change (29792 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (30312 * 10000 - 1024) * Lz t at k2
  have hR4 : SRun t 4 := hiRunLe (Nat.le_succ 4) hR
  obtain ⟨hm, hh⟩ := hiRunAt hR (show 4 < 5 by norm_num)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L4', ⟨c1, c2⟩, ⟨p1, p2⟩, -, -⟩ :=
    hiRound hiTab4 hR4 (by omega) hb (show t + 4 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L5'⟩ := hiEnd hiTab5 hR (by omega) hb hn
  refine hiBitB (m := t + 4) (j := t + 5) rfl hb (by omega) hm hs hh (by linarith) (by linarith)
    (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab5 hR (by omega) hb h
  linarith

private theorem hiRun9 {s : ℤ} {n t : ℕ} (hR : SRun t 5) (hn : t + 5 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tC 4) (tA 5) := by
  intro k k1 k2
  change (50520 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (67032 * 10000 - 1024) * Lz t at k2
  have hR4 : SRun t 4 := hiRunLe (Nat.le_succ 4) hR
  have hh := (hiRunAt hR (show 4 < 5 by norm_num)).2
  have hx : nextMain (t + 4) (t + 5) := hiRunNext hR (hiBnd hb hn)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L4', ⟨c1, c2⟩, -, ⟨q1, q2⟩, -⟩ :=
    hiRound hiTab4 hR4 (by omega) hb (show t + 4 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L5'⟩ := hiEnd hiTab5 hR (by omega) hb hn
  refine hiBitA hb hx hn hs (Or.inl hh) (by linarith) (by linarith) (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab5 hR (by omega) hb h
  linarith

private theorem hiRun10 {s : ℤ} {n t : ℕ} (hR : SRun t 6) (hn : t + 6 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tL 5) (tC 5) := by
  intro k k1 k2
  change (80312 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (111720 * 10000 - 1024) * Lz t at k2
  have hR5 : SRun t 5 := hiRunLe (Nat.le_succ 5) hR
  obtain ⟨hm, hh⟩ := hiRunAt hR (show 5 < 6 by norm_num)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L5', ⟨c1, c2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩, -⟩ :=
    hiRound hiTab5 hR5 (by omega) hb (show t + 5 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L6'⟩ := hiEnd hiTab6 hR le_rfl hb hn
  refine hiBitD (m := t + 5) (j := t + 6) rfl hb (by omega) hm hs hh (by linarith) (by linarith)
    (by linarith) (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab6 hR le_rfl hb h
  linarith

private theorem hiRun11 {s : ℤ} {n t : ℕ} (hR : SRun t 6) (hn : t + 6 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tC 5) (tA 6) := by
  intro k k1 k2
  change (111720 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (180702 * 10000 - 1024) * Lz t at k2
  have hR5 : SRun t 5 := hiRunLe (Nat.le_succ 5) hR
  have hh := (hiRunAt hR (show 5 < 6 by norm_num)).2
  have hx : nextMain (t + 5) (t + 6) := hiRunNext hR (hiBnd hb hn)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, L5', ⟨c1, c2⟩, -, ⟨q1, q2⟩, -⟩ :=
    hiRound hiTab5 hR5 (by omega) hb (show t + 5 < n by omega)
  obtain ⟨⟨⟨a3, a4⟩, -⟩, L6'⟩ := hiEnd hiTab6 hR le_rfl hb hn
  refine hiBitA hb hx hn hs (Or.inl hh) (by linarith) (by linarith) (by linarith) (fun h ↦ ?_)
  obtain ⟨⟨-, b3, b4⟩, -, -, -, ⟨p3, p4⟩, -, -⟩ := hiRound hiTab6 hR le_rfl hb h
  linarith

private theorem hiRunBlank {s : ℤ} {n t m j : ℕ} (hR : SRun t m) (hm : m ≤ 5) (hm1 : m ≠ 1)
    (hh : (rd (t + m)).h = .blank) (hnx : nextMain (t + m) j) (hj : j ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tC m) (tL (m + 1)) := by
  intro k k1 k2
  have hlt := (hiNextLt hnx).1
  have hbj : bounded j := hiBnd hb hj
  have hnext := high27Next t m j hR hm hnx hbj
  have eC : tC m * Lz t = 5 * ((tab m).2 * Lz t) := by
    unfold tC
    ring
  have eL : tL (m + 1) * Lz t = 2 * ((tab m).1 * Lz t) + 5 * ((tab m).2 * Lz t) := by
    have h : tL (m + 1) = 2 * (tab m).1 + 5 * (tab m).2 := by
      interval_cases m <;> rfl
    rw [h]
    ring
  rw [show (tC m * 10000 + 1024) * Lz t = tC m * Lz t * 10000 + 1024 * Lz t by ring, eC] at k1
  rw [show (tL (m + 1) * 10000 - 1024) * Lz t =
    tL (m + 1) * Lz t * 10000 - 1024 * Lz t by ring, eL] at k2
  obtain ⟨n1, n2⟩ := hiAbsElimLt (by norm_num) hnext
  rw [sub_mul, eL] at n1 n2
  have r := hiRound (l := (tab m).1) (k := (tab m).2) rfl hR (by omega) hb
    (show t + m < n by omega)
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, -, Lm, ⟨c1, c2⟩, -, ⟨q1, q2⟩, -⟩ := r
  rw [sub_mul] at a1 a2 b1 b2
  have haj : isMain j := hnx.2.1
  have J4 := hiL hb hj haj
  have hX := hiL hb (show t ≤ n by omega) hR.1.2.1
  have hUV : 0 ≤ (tab m).1 * Lz t ∧
      2 * ((tab m).1 * Lz t) + 100 * Lz t ≤ 5 * ((tab m).2 * Lz t) ∧
      2 * ((tab m).1 * Lz t) + 5 * ((tab m).2 * Lz t) ≤ 400000 * Lz t := by
    have h : 0 ≤ (tab m).1 ∧ 2 * (tab m).1 + 100 ≤ 5 * (tab m).2 ∧
        2 * (tab m).1 + 5 * (tab m).2 ≤ 400000 := by
      interval_cases m
      · rw [hiTab0]
        norm_num
      · exact absurd rfl hm1
      · rw [hiTab2]
        norm_num
      · rw [hiTab3]
        norm_num
      · rw [hiTab4]
        norm_num
      · rw [hiTab5]
        norm_num
    have hX0 : 0 ≤ Lz t := by omega
    obtain ⟨g1, g2, g3⟩ := h
    refine ⟨mul_nonneg g1 hX0, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right g2 hX0
      linarith
    · have := mul_le_mul_of_nonneg_right g3 hX0
      linarith
  obtain ⟨u1, u2, u3⟩ := hUV
  generalize (tab m).1 * Lz t = U at k2 n1 n2 a1 a2 u1 u2 u3
  generalize (tab m).2 * Lz t = V at k1 k2 n1 n2 b1 b2 u2 u3
  have hcase : cpos (t + m) + Lz (t + m) + 4 ≤ hiQz (t + m) := by linarith
  refine hiBitA hb hnx hj hs (Or.inr hcase) (by linarith) (by linarith) (by linarith)
    (fun h ↦ ?_)
  obtain ⟨-, -, -, -, -, -, ⟨p1, p2⟩, -⟩ := hiMain hb h haj
  have hK := highOriginK j hbj (highNextBlank _ _ hbj hnx hh)
  have e9 : (10 : ℤ) ^ 9 = 1000000000 := by norm_num
  rw [e9] at hK
  obtain ⟨o1, o2⟩ := hiAbsElimLt (by norm_num) hK
  linarith

private theorem hiHasNext {n i : ℕ} (hb : bounded n) (hi : i + 2 ≤ n) (hm : isMain i) :
    ∃ j, nextMain i j ∧ j ≤ n := by
  obtain ⟨j, hj⟩ := lenNextMain i (hiBnd hb hi) hm
  have := (hiNextLt hj).2
  exact ⟨j, hj, by omega⟩

private theorem hiRun2 {s : ℤ} {n t : ℕ} (ho : originPt t)
    (hc : ((rd t).h = .S ∧ t + 1 ≤ n) ∨ ∃ j, nextMain t j ∧ j ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) : onesBetween s n (Lz t) (tC 0) (tL 1) := by
  have hR0 : SRun t 0 := ⟨ho, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  have hm : isMain t := ho.2.1
  have htn : t < n := by
    rcases hc with ⟨-, h⟩ | ⟨j, h, hj⟩
    · omega
    · have := (hiNextLt h).1
      omega
  rcases hiH hb htn hm with hh | hh
  swap
  · rcases hc with ⟨h, -⟩ | ⟨j, hnx, hj⟩
    · rw [h] at hh
      exact absurd hh Mark.noConfusion
    · exact hiRunBlank (m := 0) hR0 (by omega) (by omega) hh hnx hj hb hs
  have hR : SRun t 1 := by
    refine ⟨ho, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    exact ⟨ho.1, hm, hh⟩
  intro k k1 k2
  change (1920 * 10000 + 1024) * Lz t ≤ 5120000 * k at k1
  change 5120000 * k < (2432 * 10000 - 1024) * Lz t at k2
  have r0 := hiRound hiTab0 hR0 (by omega) hb (show t + 0 < n by omega)
  rw [Nat.add_zero] at r0
  obtain ⟨⟨⟨-, -⟩, b1, b2⟩, -, L0', ⟨c1, c2⟩, -, ⟨q1, q2⟩, -⟩ := r0
  obtain ⟨⟨⟨a1, a2⟩, -⟩, L1'⟩ := hiEnd hiTab1 hR (by omega) hb (show t + 1 ≤ n by omega)
  by_cases e : n = t + 1
  · have hx : nextMain t (t + 1) := hiRunNext (y := 0) hR (hiBnd hb (by omega))
    exact hiBitA hb hx (by omega) hs (Or.inl hh) (by linarith) (by linarith) (by linarith)
      (fun h ↦ absurd h (by omega))
  have h1n : t + 1 < n := by omega
  obtain ⟨⟨-, b3, b4⟩, hm1, -, ⟨c3, c4⟩, -, ⟨q3, q4⟩, -⟩ :=
    hiRound hiTab1 hR (by omega) hb h1n
  have hC := hiPos (s := s) hb (show t ≤ n by omega) hs
  have hC1 := hiPos (s := s) hb (show t + 1 ≤ n by omega) hs
  have hR1 := hiRNext (s := s) (v := k - 1) hb htn hm hs (Or.inl hh) (by linarith) (by linarith)
  have hH := hiHeadRange hb h1n hm1 hs
  refine hiBit (R := hiSg s (t + 1) - headTerm s (t + 1)) (by omega) ?_ ?_ ?_
  · have hq : pow2 (s + hiQz (t + 1)) ≤ pow2 (s + (k - 1)) := hiPowLe (by linarith)
    have h2k : pow2 (s + k) = 2 * pow2 (s + (k - 1)) := by
      rw [hiPowDouble (show 1 ≤ s + k by omega), add_sub_assoc]
    omega
  · have hp : 0 < pow2 (s + hiQz (t + 1) - 1) := hiPowPos (by omega)
    omega
  · have hG : Gv s n - (hiSg s (t + 1) - headTerm s (t + 1)) =
        (Gv s n - hiSg s (t + 1 + 1)) + grp1 s (t + 1) := by
      rw [hiSgMain s hm1]
      ring
    rw [hG]
    have hk1 : k + 1 ≤ cpos (t + 1) + Lz (t + 1) := by linarith
    have he : 0 ≤ s + k + 1 := by omega
    have hle : (s + k + 1 - s) * 10000000 ≤ 9999999 * Lz (t + 1) := by linarith
    refine dvd_add ?_ ?_
    · refine hiUp hb hs hm1 (Nat.le_succ _) (by omega) (by omega) he hle (fun i hi hin hmi ↦ ?_)
      have := hiFar hb hin (show t + 1 < i by omega) hm1 hmi
      omega
    · rw [hiGrpEq s hm1]
      refine dvd_sub (hiPendDiv hb (by omega) hm1 (by omega) hs he hle) ?_
      split_ifs
      · exact dvd_mul_of_dvd_right (hiPowDvd he (by omega)) _
      · exact dvd_zero _

theorem highRun1 (s : ℤ) (n t : ℕ) :
    SRun t 1 → t + 3 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tL 0) (tA 0) :=
  fun hR hn hb hs ↦ hiRun1 hR (by omega) hb hs

theorem highRun2 (s : ℤ) (n t : ℕ) :
    originPt t → t + 2 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tC 0) (tL 1) :=
  fun ho hn hb hs ↦ hiRun2 ho (Or.inr (hiHasNext hb hn ho.2.1)) hb hs

theorem highRun3 (s : ℤ) (n t : ℕ) :
    SRun t 2 → t + 4 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tL 1) (tL 2) :=
  fun hR hn hb hs ↦ hiRun3 hR (by omega) hb hs

theorem highRun4 (s : ℤ) (n t : ℕ) :
    SRun t 3 → t + 5 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tL 2) (tA 2) :=
  fun hR hn hb hs ↦ hiRun4 hR (by omega) hb hs

theorem highRun5 (s : ℤ) (n t : ℕ) :
    SRun t 3 → t + 5 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tC 2) (tA 3) :=
  fun hR hn hb hs ↦ hiRun5 hR (by omega) hb hs

theorem highRun6 (s : ℤ) (n t : ℕ) :
    SRun t 4 → t + 6 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tL 3) (tC 3) :=
  fun hR hn hb hs ↦ hiRun6 hR (by omega) hb hs

theorem highRun7 (s : ℤ) (n t : ℕ) :
    SRun t 4 → t + 6 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tC 3) (tL 4) :=
  fun hR hn hb hs ↦ hiRun7 hR (by omega) hb hs

theorem highRun8 (s : ℤ) (n t : ℕ) :
    SRun t 5 → t + 7 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tL 4) (tA 4) :=
  fun hR hn hb hs ↦ hiRun8 hR (by omega) hb hs

theorem highRun9 (s : ℤ) (n t : ℕ) :
    SRun t 5 → t + 7 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tC 4) (tA 5) :=
  fun hR hn hb hs ↦ hiRun9 hR (by omega) hb hs

theorem highRun10 (s : ℤ) (n t : ℕ) :
    SRun t 6 → t + 8 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tL 5) (tC 5) :=
  fun hR hn hb hs ↦ hiRun10 hR (by omega) hb hs

theorem highRun11 (s : ℤ) (n t : ℕ) :
    SRun t 6 → t + 8 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tC 5) (tA 6) :=
  fun hR hn hb hs ↦ hiRun11 hR (by omega) hb hs

theorem highRunBlank (s : ℤ) (n t m : ℕ) :
    SRun t m → m ≤ 5 → m ≠ 1 → (rd (t + m)).h = .blank →
      t + m + 2 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      onesBetween s n (Lz t) (tC m) (tL (m + 1)) := by
  intro hR hm hm1 hh hn hb hs
  have ha := (highSRun t m hR (hiBnd hb (by omega))).2.1
  obtain ⟨j, hj, hjn⟩ := hiHasNext hb hn ha
  exact hiRunBlank hR hm hm1 hh hj hjn hb hs

private theorem hiRunLongS {s k : ℤ} {n t z : ℕ} (hR : SRun t z) (hz : 6 ≤ z)
    (hh : (rd (t + z)).h = .S) (hn : t + z + 1 ≤ n) (hb : bounded n) (hs : (n : ℤ) + 2 ≤ s)
    (hk : (10002 * Lz (t + z) ≤ 10000 * k ∧
          10000 * k < 25000 * Kz (t + z) - 2 * Lz (t + z)) ∨
        (25000 * Kz (t + z) + 2 * Lz (t + z) ≤ 10000 * k ∧
          10000 * k < 22498 * Lz (t + z))) :
    zTestBit (Gv s n) (s + k) = true := by
  have hbm : bounded (t + z) := hiBnd hb (by omega)
  have hm := (highSRun t z hR hbm).2.1
  obtain ⟨r1, r2, -⟩ := high28 t z hR hz hbm
  have hmn : t + z < n := by omega
  have ha' : isMain (t + z + 1) :=
    (hiStepNonblank (hiNext hb hmn) (by rw [hh]; exact Mark.noConfusion)).1
  have hnx : nextMain (t + z) (t + z + 1) :=
    ⟨hm, ha', hiSome hb (by omega), Or.inl rfl⟩
  have HL := hiL hb (Nat.le_of_lt hmn) hm
  obtain ⟨-, -, -, -, s5, ⟨s6, s7⟩, ⟨s8, s9⟩, ⟨s10, s11⟩, s12⟩ := hiMain hb hmn hm
  obtain ⟨⟨g1, g2⟩, gS, -⟩ := hi18 (hiBnd hb (show t + z + 1 ≤ n by omega)) hnx
  obtain ⟨g3, g4⟩ := gS hh
  have hP : t + z + 1 < n → 22498 * Lz (t + z) ≤ 10000 * hiPz (t + z + 1) := by
    intro h
    obtain ⟨-, -, -, -, t5, -, ⟨t8, t9⟩, -⟩ := hiMain hb h ha'
    linarith
  rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact hiBitD rfl hb hmn hm hs hh (by linarith) (by linarith) (by linarith) (by linarith)
      (fun h ↦ by have := hP h; linarith)
  · exact hiBitA hb hnx hn hs (Or.inl hh) (by linarith) (by linarith) (by linarith)
      (fun h ↦ by have := hP h; linarith)

theorem highRunLongS (s : ℤ) (n t z : ℕ) (k : ℤ) :
    SRun t z → 6 ≤ z → (rd (t + z)).h = .S →
      t + z + 2 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      (10002 * Lz (t + z) ≤ 10000 * k ∧
          10000 * k < 25000 * Kz (t + z) - 2 * Lz (t + z)) ∨
        (25000 * Kz (t + z) + 2 * Lz (t + z) ≤ 10000 * k ∧
          10000 * k < 22498 * Lz (t + z)) →
      zTestBit (Gv s n) (s + k) = true :=
  fun hR hz hh hn hb hs hk ↦ hiRunLongS hR hz hh (by omega) hb hs hk

private theorem hiRunLongBlank {s k : ℤ} {n t z j : ℕ} (hR : SRun t z) (hz : 6 ≤ z)
    (hh : (rd (t + z)).h = .blank) (hnx : nextMain (t + z) j) (hj : j ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) (k1 : 25000 * Kz (t + z) + 2 * Lz (t + z) ≤ 10000 * k)
    (k2 : 10000 * k < 25000 * Kz (t + z) + 9998 * Lz (t + z)) :
    zTestBit (Gv s n) (s + k) = true := by
  have hlt := (hiNextLt hnx).1
  have hbm : bounded (t + z) := hiBnd hb (by omega)
  have hm := (highSRun t z hR hbm).2.1
  obtain ⟨r1, r2, -⟩ := high28 t z hR hz hbm
  have hmn : t + z < n := by omega
  have HL := hiL hb (Nat.le_of_lt hmn) hm
  obtain ⟨-, -, -, -, s5, ⟨s6, s7⟩, ⟨s8, s9⟩, ⟨s10, s11⟩, s12⟩ := hiMain hb hmn hm
  obtain ⟨⟨g1, g2⟩, -, gB⟩ := hi18 (hiBnd hb hj) hnx
  obtain ⟨g3, g4⟩ := gB (by rw [hh]; exact Mark.noConfusion)
  have haj : isMain j := hnx.2.1
  refine hiBitA hb hnx hj hs (Or.inr (by linarith)) (by linarith) (by linarith) (by linarith)
    (fun h ↦ ?_)
  obtain ⟨-, -, -, -, t5, -, ⟨t8, t9⟩, -⟩ := hiMain hb h haj
  linarith

theorem highRunLongBlank (s : ℤ) (n t z : ℕ) (k : ℤ) :
    SRun t z → 6 ≤ z → (rd (t + z)).h = .blank →
      t + z + 2 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      25000 * Kz (t + z) + 2 * Lz (t + z) ≤ 10000 * k →
      10000 * k < 25000 * Kz (t + z) + 9998 * Lz (t + z) →
      zTestBit (Gv s n) (s + k) = true := by
  intro hR hz hh hn hb hs k1 k2
  have ha := (highSRun t z hR (hiBnd hb (by omega))).2.1
  obtain ⟨j, hj, hjn⟩ := hiHasNext hb hn ha
  exact hiRunLongBlank hR hz hh hj hjn hb hs k1 k2

theorem highStable (s : ℤ) (n i : ℕ) (x : ℤ) :
    originPt i → i ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      x ≤ 9999 * Lz i / 10000 →
      Fc s n x = Fc s i x := by
  intro ho hi hb hs hx
  unfold Fc piT
  split_ifs with h0
  · rfl
  refine congrArg ones ?_
  have hm : isMain i := ho.2.1
  have hbi : bounded i := hiBnd hb hi
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb hi hm
  have hx' : x * 10000 ≤ 9999 * Lz i := by omega
  obtain ⟨e, ee⟩ : ∃ e, e = x + s := ⟨_, rfl⟩
  rw [← ee]
  have he : 0 ≤ e := by omega
  have hdiv : pow2 e ∣ Gv s n - Gv s i := by
    by_cases hne : n = i
    · rw [hne, sub_self]
      exact dvd_zero _
    have hin : i < n := by omega
    have hPi : 4 * Lz i ≤ 2 * hiPz i ∧ e ≤ s + hiPz i := by
      obtain ⟨-, -, -, -, -, -, ⟨g1, g2⟩, -⟩ := hiMain hb hin hm
      have hK := highOriginK i hbi ho
      have e9 : (10 : ℤ) ^ 9 = 1000000000 := by norm_num
      rw [e9] at hK
      obtain ⟨o1, o2⟩ := hiAbsElimLt (by norm_num) hK
      omega
    by_cases ei : i = 0
    · have hh0 : (rd i).h = .S := by
        obtain ⟨w, hw, -, hwh, -⟩ := initReading0
        rw [ei]
        unfold rd
        rw [hw]
        exact hwh
      have hn1 := hiNext hb hin
      have ha1 : isMain (i + 1) :=
        (hiStepNonblank hn1 (by rw [hh0]; exact Mark.noConfusion)).1
      have hnx : nextMain i (i + 1) := ⟨hm, ha1, hiSome hb (by omega), Or.inl rfl⟩
      obtain ⟨⟨g1, g2⟩, gS, -⟩ := hi18 (hiBnd hb (show i + 1 ≤ n by omega)) hnx
      obtain ⟨g3, g4⟩ := gS hh0
      have hK := highOriginK i hbi ho
      have e9 : (10 : ℤ) ^ 9 = 1000000000 := by norm_num
      rw [e9] at hK
      obtain ⟨o1, o2⟩ := hiAbsElimLt (by norm_num) hK
      have hG0 : Gv s i = Zs s i := by
        rw [ei]
        simp [Gv, zsum]
      have hS0 : hiSg s i = 0 := by
        rw [ei]
        simp [hiSg, zsum]
      have hS1 : hiSg s (i + 1) = grp1 s i - headTerm s i := by
        rw [hiSgMain s hm, hS0, zero_add]
      have hZ : Zs s 0 = Zs s i := by rw [ei]
      have hg0 : grp1 s i = Zs s i - 3 * pow2 (s + cpos i + Lz i) := by
        unfold grp1
        rw [hh0, ite_eq_left ei, hZ]
      have hGG : Gv s n - Gv s i =
          (Gv s n - hiSg s (i + 1)) - 3 * pow2 (s + cpos i + Lz i) - headTerm s i := by
        rw [hG0, hS1, hg0]
        ring
      rw [hGG]
      refine dvd_sub (dvd_sub ?_ ?_) ?_
      · refine hiUpMain hb hs ha1 (by omega) (by omega) he (by omega) (fun h ↦ ?_)
        obtain ⟨-, -, -, -, -, -, ⟨p1, p2⟩, -⟩ := hiMain hb h ha1
        have hxP : x ≤ hiPz (i + 1) := by omega
        omega
      · exact dvd_mul_of_dvd_right (hiPowDvd he (by omega)) _
      · obtain ⟨hH, -⟩ := hiHead hb hin hm hs
        have hQ : hiQz i = hiPz i + Kz i + 2 := by rw [hiQz]
        obtain ⟨-, hPe⟩ := hPi
        have hQe : e ≤ s + hiQz i := by omega
        rw [hH]
        exact dvd_sub (hiPowDvd he hQe) (dvd_mul_of_dvd_right (hiPowDvd he hPe) _)
    · have hG : Gv s i = pending s i + hiSg s i := highGSplit s i hbi (by omega)
      have hGG : Gv s n - Gv s i = (Gv s n - hiSg s i) - pending s i := by
        rw [hG]
        ring
      rw [hGG]
      have hle : (e - s) * 10000000 ≤ 9999999 * Lz i := by omega
      exact dvd_sub (hiUpMain hb hs hm (by omega) hi he hle (fun _ ↦ hPi.2))
        (hiPendDiv hb hi hm ei hs he hle)
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)

private theorem hiSdRec (n : ℕ) :
    (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

private theorem hiSdApp (a x y : ℕ) (hx : x < 2 ^ a) :
    (Nat.digits 2 (x + 2 ^ a * y)).sum = (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  induction a generalizing x y with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp
  | succ a ih =>
    have e : x + 2 ^ (a + 1) * y = x + 2 ^ a * y * 2 := by ring
    have h2 : x / 2 < 2 ^ a := by
      rw [pow_succ] at hx
      omega
    rw [e, hiSdRec, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by norm_num),
      ih _ _ h2, hiSdRec x]
    ring

private theorem hiSdFull (m : ℕ) : (Nat.digits 2 (2 ^ m - 1)).sum = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.one_le_two_pow (n := m)
    have h2 : (2 ^ (m + 1) - 1) % 2 = 1 := by
      rw [pow_succ]
      omega
    have h3 : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by
      rw [pow_succ]
      omega
    rw [hiSdRec, h2, h3, ih, add_comm]

private theorem hiOnesNonneg (a : ℤ) : 0 ≤ ones a :=
  Int.natCast_nonneg _

private theorem hiOnesCast (n : ℕ) : ones (n : ℤ) = ((Nat.digits 2 n).sum : ℤ) := by
  unfold ones
  rw [Int.toNat_natCast]

private theorem hiOnesApp (a x y : ℤ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hxa : x < pow2 a)
    (hy : 0 ≤ y) : ones (x + pow2 a * y) = ones x + ones y := by
  obtain ⟨X, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  rw [hiPowOf ha] at hxa ⊢
  have h : (X : ℤ) + 2 ^ a.toNat * (Y : ℤ) = ((X + 2 ^ a.toNat * Y : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [h, hiOnesCast, hiOnesCast, hiOnesCast, hiSdApp _ _ _ (by exact_mod_cast hxa)]
  push_cast
  rfl

private theorem hiOnesFull (a : ℤ) (ha : 0 ≤ a) : ones (pow2 a - 1) = a := by
  have h : pow2 a - 1 = ((2 ^ a.toNat - 1 : ℕ) : ℤ) := by
    rw [hiPowOf ha, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rfl
  rw [h, hiOnesCast, hiSdFull, Int.toNat_of_nonneg ha]

private theorem hiModSplit (W a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    W % pow2 b = W % pow2 a + pow2 a * (W / pow2 a % pow2 (b - a)) := by
  have hp : 0 < pow2 a := hiPowPos ha
  have hq : 0 < pow2 (b - a) := hiPowPos (sub_nonneg.mpr hab)
  have hpq : pow2 b = pow2 a * pow2 (b - a) := by
    rw [hiPowAdd ha (sub_nonneg.mpr hab), add_sub_cancel]
  rw [hpq]
  generalize pow2 a = p at hp ⊢
  generalize pow2 (b - a) = q at hq ⊢
  have r1 := Int.emod_nonneg W hp.ne'
  have r2 := Int.emod_lt_of_pos W hp
  have r3 := Int.emod_nonneg (W / p) hq.ne'
  have r4 := Int.emod_lt_of_pos (W / p) hq
  have hW : W = (W % p + p * (W / p % q)) + p * q * (W / p / q) := by
    have h1 := Int.emod_add_mul_ediv W p
    have h2 := Int.emod_add_mul_ediv (W / p) q
    linear_combination -h1 - p * h2
  have h0 : 0 ≤ W % p + p * (W / p % q) := add_nonneg r1 (mul_nonneg hp.le r3)
  have h1 : W % p + p * (W / p % q) < p * q := by
    have := mul_le_mul_of_nonneg_left (show W / p % q ≤ q - 1 by omega) hp.le
    linarith
  conv_lhs => rw [hW]
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

private theorem hiOnesSplit (W a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ones (W % pow2 b) = ones (W % pow2 a) + ones (W / pow2 a % pow2 (b - a)) := by
  have hp : 0 < pow2 a := hiPowPos ha
  have hq : 0 < pow2 (b - a) := hiPowPos (sub_nonneg.mpr hab)
  rw [hiModSplit W a b ha hab]
  exact hiOnesApp a _ _ ha (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
    (Int.emod_nonneg _ hq.ne')

private theorem hiFMono (s : ℤ) (n : ℕ) {x y : ℤ} (h : x ≤ y) : Fc s n x ≤ Fc s n y := by
  unfold Fc piT
  by_cases h1 : x + s ≤ 0
  · rw [ite_eq_left h1]
    split_ifs
    · exact le_rfl
    · exact hiOnesNonneg _
  have h2 : ¬y + s ≤ 0 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, hiOnesSplit (Gv s n) (x + s) (y + s) (by omega) (by omega)]
  have := hiOnesNonneg (Gv s n / pow2 (x + s) % pow2 (y + s - (x + s)))
  omega

private theorem hiFNonneg (s : ℤ) (n : ℕ) (x : ℤ) : 0 ≤ Fc s n x := by
  unfold Fc piT
  split_ifs
  · exact le_rfl
  · exact hiOnesNonneg _

private theorem hiAllOnes (G a : ℤ) (ha : 0 ≤ a) (m : ℕ)
    (h : ∀ j : ℕ, j < m → zTestBit G (a + j) = true) :
    G / pow2 a % pow2 m = pow2 m - 1 := by
  induction m with
  | zero =>
    rw [show pow2 ((0 : ℕ) : ℤ) = 1 from rfl, Int.emod_one, sub_self]
  | succ m ih =>
    have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    rw [hiModSplit _ (m : ℤ) ((m + 1 : ℕ) : ℤ) hm0 (by omega),
      ih (fun j hj ↦ h j (by omega)),
      show ((m + 1 : ℕ) : ℤ) - m = 1 by push_cast; ring]
    have h1 : G / pow2 a / pow2 m = G / pow2 (a + m) := by
      rw [Int.ediv_ediv_of_nonneg (hiPowNonneg _), hiPowAdd ha hm0]
    have h2 := h m (Nat.lt_succ_self m)
    rw [hiTestBit _ _ (by omega)] at h2
    have h3 := of_decide_eq_true h2
    rw [h1, show pow2 1 = 2 from rfl, h3,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, hiPowSucc hm0]
    ring

private theorem hiFRun {s u y : ℤ} {n : ℕ} (hs : 1 ≤ s) (hu : 0 ≤ u) (huy : u ≤ y)
    (h : ∀ k, u ≤ k → k < y → zTestBit (Gv s n) (s + k) = true) :
    Fc s n u + (y - u) ≤ Fc s n y := by
  unfold Fc piT
  rw [ite_eq_right (show ¬u + s ≤ 0 by omega), ite_eq_right (show ¬y + s ≤ 0 by omega),
    hiOnesSplit (Gv s n) (u + s) (y + s) (by omega) (by omega),
    show y + s - (u + s) = y - u by ring]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, y - u = m := ⟨(y - u).toNat, by omega⟩
  have hbits : ∀ j : ℕ, j < m → zTestBit (Gv s n) (u + s + j) = true := by
    intro j hj
    have h' := h (u + j) (by omega) (by omega)
    rwa [show s + (u + j) = u + s + j by ring] at h'
  rw [hm, hiAllOnes _ _ (by omega) m hbits, hiOnesFull _ (Int.natCast_nonneg m)]

private theorem hiFBits {s x u y : ℤ} {n : ℕ} (hs : 1 ≤ s) (hx : x ≤ u) (hu : 0 ≤ u)
    (huy : u ≤ y) (h : ∀ k, u ≤ k → k < y → zTestBit (Gv s n) (s + k) = true) :
    Fc s n x + (y - u) ≤ Fc s n y := by
  have h1 := hiFMono s n hx
  have h2 := hiFRun hs hu huy h
  omega

private def hiLo (L a : ℤ) : ℤ := (a * 10000 + 1024) * L / 5120000 + 1

private def hiHi (L b : ℤ) : ℤ := (b * 10000 - 1024) * L / 5120000

private theorem hiLoSpec (L a : ℤ) :
    (a * 10000 + 1024) * L < 5120000 * hiLo L a ∧
      5120000 * hiLo L a ≤ (a * 10000 + 1024) * L + 5120000 := by
  unfold hiLo
  generalize (a * 10000 + 1024) * L = m
  omega

private theorem hiHiSpec (L b : ℤ) :
    (b * 10000 - 1024) * L - 5120000 < 5120000 * hiHi L b ∧
      5120000 * hiHi L b ≤ (b * 10000 - 1024) * L := by
  unfold hiHi
  generalize (b * 10000 - 1024) * L = m
  omega

private theorem hiLoNonneg {L a : ℤ} (hL : 0 ≤ L) (ha : 0 ≤ a) : 0 ≤ hiLo L a := by
  have h : 0 ≤ (a * 10000 + 1024) * L / 5120000 :=
    Int.ediv_nonneg (mul_nonneg (by omega) hL) (by norm_num)
  unfold hiLo
  omega

private theorem hiHiLo {L a b : ℤ} (h : b ≤ a) (hL : 0 ≤ L) : hiHi L b ≤ hiLo L a := by
  have h1 : (b * 10000 - 1024) * L ≤ (a * 10000 + 1024) * L :=
    mul_le_mul_of_nonneg_right (by omega) hL
  have h2 := Int.ediv_le_ediv (c := 5120000) (by norm_num) h1
  unfold hiHi hiLo
  omega

private theorem hiFCut {s L a b x y : ℤ} {n : ℕ} (hU : onesBetween s n L a b) (hs : 1 ≤ s)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hx : x ≤ hiLo L a) (h1 : hiLo L a ≤ y) (h2 : y ≤ hiHi L b) :
    5120000 * Fc s n x + 5120000 * y - (a * 10000 + 1024) * L - 5120000 ≤
      5120000 * Fc s n y := by
  obtain ⟨p1, p2⟩ := hiLoSpec L a
  obtain ⟨-, q2⟩ := hiHiSpec L b
  have h0 := hiLoNonneg hL ha
  have F : Fc s n x + (y - hiLo L a) ≤ Fc s n y :=
    hiFBits hs hx h0 h1 (fun k k1 k2 ↦ hU k (by omega) (by omega))
  omega

private theorem hiFFull {s L a b x : ℤ} {n : ℕ} (hU : onesBetween s n L a b) (hs : 1 ≤ s)
    (hL : 100000000000000000000000000000 < L) (ha : 0 ≤ a) (hab : a + 4 ≤ b)
    (hx : x ≤ hiLo L a) :
    5120000 * Fc s n x + ((b - a) * 10000 - 2048) * L - 10240000 ≤
      5120000 * Fc s n (hiHi L b) := by
  have hL0 : 0 ≤ L := by omega
  obtain ⟨-, p2⟩ := hiLoSpec L a
  obtain ⟨q1, -⟩ := hiHiSpec L b
  have h1 : hiLo L a ≤ hiHi L b := by
    have h : ((a + 4) * 10000 - 1024) * L ≤ (b * 10000 - 1024) * L :=
      mul_le_mul_of_nonneg_right (by omega) hL0
    have h' : 5120000 * hiLo L a < 5120000 * hiHi L b + 1 := by linarith
    omega
  have F := hiFCut hU hs hL0 ha hx h1 le_rfl
  linarith

def partialCount : ℕ → ℤ
  | 1 => 249
  | 2 => 624
  | 3 => 974
  | 4 => 4161
  | 5 => 7487
  | _ => 0

private theorem hiBase {s : ℤ} {n t : ℕ} (hR : SRun t 6) (hn : t + 6 ≤ n) (hb : bounded n)
    (hs : (n : ℤ) + 2 ≤ s) :
    63 * Lz (t + 6) < 100 * Fc s n (9999 * Lz (t + 6) / 10000) := by
  have R1 : SRun t 1 := hiRunLe (by omega) hR
  have R2 : SRun t 2 := hiRunLe (by omega) hR
  have R3 : SRun t 3 := hiRunLe (by omega) hR
  have R4 : SRun t 4 := hiRunLe (by omega) hR
  have R5 : SRun t 5 := hiRunLe (by omega) hR
  have ho : originPt t := hR.1
  obtain ⟨-, hh0⟩ := hiRunAt hR (show 0 < 6 by norm_num)
  rw [Nat.add_zero] at hh0
  have hc : ((rd t).h = .S ∧ t + 1 ≤ n) ∨ ∃ j, nextMain t j ∧ j ≤ n :=
    Or.inl ⟨hh0, by omega⟩
  have HL := hiL hb (show t ≤ n by omega) ho.2.1
  obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := hiEnd hiTab6 hR le_rfl hb hn
  have U1 := hiRun1 (s := s) R1 (by omega) hb hs
  have U2 := hiRun2 (s := s) ho hc hb hs
  have U3 := hiRun3 (s := s) R2 (by omega) hb hs
  have U4 := hiRun4 (s := s) R3 (by omega) hb hs
  have U5 := hiRun5 (s := s) R3 (by omega) hb hs
  have U6 := hiRun6 (s := s) R4 (by omega) hb hs
  have U7 := hiRun7 (s := s) R4 (by omega) hb hs
  have U8 := hiRun8 (s := s) R5 (by omega) hb hs
  have U9 := hiRun9 (s := s) R5 (by omega) hb hs
  have U10 := hiRun10 (s := s) hR (by omega) hb hs
  have U11 := hiRun11 (s := s) hR (by omega) hb hs
  have hs1 : 1 ≤ s := by omega
  generalize Lz t = L at a1 a2 HL U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 U11
  have hL0 : 0 ≤ L := by omega
  have G1 := hiFFull (a := 512) (b := 1152) (x := 0) U1 hs1 HL (by decide) (by decide)
    (hiLoNonneg hL0 (by decide))
  have G2 := hiFFull (a := 1920) (b := 2432) (x := hiHi L 1152) U2 hs1 HL (by decide) (by decide)
    (hiHiLo (by decide) hL0)
  have G3 := hiFFull (a := 2432) (b := 4352) (x := hiHi L 2432) U3 hs1 HL (by decide) (by decide)
    (hiHiLo (by decide) hL0)
  have G4 := hiFFull (a := 4352) (b := 5472) (x := hiHi L 4352) U4 hs1 HL (by decide) (by decide)
    (hiHiLo (by decide) hL0)
  have G5 := hiFFull (a := 9120) (b := 9792) (x := hiHi L 5472) U5 hs1 HL (by decide) (by decide)
    (hiHiLo (by decide) hL0)
  have G6 := hiFFull (a := 13472) (b := 16320) (x := hiHi L 9792) U6 hs1 HL (by decide) (by decide)
    (hiHiLo (by decide) hL0)
  have G7 := hiFFull (a := 16320) (b := 29792) (x := hiHi L 16320) U7 hs1 HL (by decide) (by decide)
    (hiHiLo (by decide) hL0)
  have G8 := hiFFull (a := 29792) (b := 30312) (x := hiHi L 29792) U8 hs1 HL (by decide) (by decide)
    (hiHiLo (by decide) hL0)
  have G9 := hiFFull (a := 50520) (b := 67032) (x := hiHi L 30312) U9 hs1 HL (by decide) (by decide)
    (hiHiLo (by decide) hL0)
  have G10 := hiFFull (a := 80312) (b := 111720) (x := hiHi L 67032) U10 hs1 HL (by decide)
    (by decide)
    (hiHiLo (by decide) hL0)
  have G11 := hiFFull (a := 111720) (b := 180702) (x := hiHi L 111720) U11 hs1 HL (by decide)
    (by decide)
    (hiHiLo (by decide) hL0)
  have G0 := hiFNonneg s n 0
  have hy : hiHi L 180702 ≤ 9999 * Lz (t + 6) / 10000 := by
    obtain ⟨-, q2⟩ := hiHiSpec L 180702
    omega
  have Gm := hiFMono s n hy
  omega

theorem high31 (s : ℤ) (n t z : ℕ) :
    SRun t z → 6 ≤ z → t + z ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      63 * Lz (t + z) < 100 * Fc s n (9999 * Lz (t + z) / 10000) := by
  intro hR hz
  revert hR
  induction z, hz using Nat.le_induction with
  | base => exact fun hR hn hb hs ↦ hiBase hR hn hb hs
  | succ z hz ih =>
    intro hR hn hb hs
    have hRz : SRun t z := hiRunLe (Nat.le_succ z) hR
    have ih := ih hRz (by omega) hb hs
    have hbz : bounded (t + (z + 1)) := hiBnd hb hn
    have hbm : bounded (t + z) := hiBnd hb (by omega)
    obtain ⟨hm, hh⟩ := hiRunAt hR (Nat.lt_succ_self z)
    obtain ⟨r1, r2, -⟩ := high28 t z hRz hz hbm
    obtain ⟨n1, n2⟩ := high28Next t z (t + (z + 1)) hRz hz (hiRunNext hR hbz) hbz
    have HL := hiL hb (show t + z ≤ n by omega) hm
    have hrun : ∀ k, (10002 * Lz (t + z) ≤ 10000 * k ∧
          10000 * k < 25000 * Kz (t + z) - 2 * Lz (t + z)) ∨
        (25000 * Kz (t + z) + 2 * Lz (t + z) ≤ 10000 * k ∧
          10000 * k < 22498 * Lz (t + z)) →
        zTestBit (Gv s n) (s + k) = true :=
      fun k ↦ hiRunLongS hRz hz hh (by omega) hb hs
    generalize Lz (t + z) = L at *
    generalize Kz (t + z) = K at *
    generalize Lz (t + (z + 1)) = L' at *
    obtain ⟨u1, hu1⟩ : ∃ u, u = 10002 * L / 10000 + 1 := ⟨_, rfl⟩
    obtain ⟨y1, hy1⟩ : ∃ u, u = (25000 * K - 2 * L) / 10000 := ⟨_, rfl⟩
    obtain ⟨u2, hu2⟩ : ∃ u, u = (25000 * K + 2 * L) / 10000 + 1 := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ u, u = 22498 * L / 10000 := ⟨_, rfl⟩
    have B1 : 10002 * L < 10000 * u1 ∧ 10000 * u1 ≤ 10002 * L + 10000 := by omega
    have B2 : 25000 * K - 2 * L - 10000 < 10000 * y1 ∧ 10000 * y1 ≤ 25000 * K - 2 * L := by
      omega
    have B3 : 25000 * K + 2 * L < 10000 * u2 ∧ 10000 * u2 ≤ 25000 * K + 2 * L + 10000 := by
      omega
    have B4 : 22498 * L - 10000 < 10000 * y2 ∧ 10000 * y2 ≤ 22498 * L := by omega
    have F1 : Fc s n (9999 * L / 10000) + (y1 - u1) ≤ Fc s n y1 :=
      hiFBits (by omega) (by omega) (by omega) (by omega)
        (fun k k1 k2 ↦ hrun k (Or.inl ⟨by omega, by omega⟩))
    have F2 : Fc s n y1 + (y2 - u2) ≤ Fc s n y2 :=
      hiFBits (by omega) (by omega) (by omega) (by omega)
        (fun k k1 k2 ↦ hrun k (Or.inr ⟨by omega, by omega⟩))
    have hy : y2 ≤ 9999 * L' / 10000 := by omega
    have Gm := hiFMono s n hy
    omega

private theorem hiFcZero (s x : ℤ) (w : ReadingStart) (hw : reading 0 = some w) (hs : 0 ≤ s)
    (hx : 0 < x) : Fc s 0 x = piT x (stX w) := by
  have er : rd 0 = w := by
    unfold rd
    rw [hw]
    rfl
  have hG : Gv s 0 = pow2 s * stX w := by
    have h : Gv s 0 = Zs s 0 := add_zero _
    rw [h]
    unfold Zs
    rw [er, show cpos 0 = 0 from rfl, add_zero]
  unfold Fc piT
  rw [ite_eq_right (show ¬x + s ≤ 0 by omega), ite_eq_right (show ¬x ≤ 0 by omega), hG,
    add_comm x s, ← hiPowAdd hs hx.le, Int.mul_emod_mul_of_pos _ _ (hiPowPos hs)]
  have h := hiOnesApp s 0 (stX w % pow2 x) hs le_rfl (hiPowPos hs)
    (Int.emod_nonneg _ (hiPowPos hx.le).ne')
  rw [zero_add] at h
  rw [h, show ones 0 = 0 by simp [ones], zero_add]

theorem high30 (s : ℤ) (n t : ℕ) :
    originPt t → t ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      Lz t < 4 * Fc s n (9999 * Lz t / 10000) := by
  intro ho htn hb hs
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hm : isMain t := ho.2.1
    have hbt : bounded t := hiBnd hb htn
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hiSize hb htn hm
    by_cases e : t = 0
    · subst e
      rw [highStable s n 0 _ ho htn hb hs le_rfl]
      obtain ⟨w, hw, -, -, hL, -⟩ := initReading0
      have er : rd 0 = w := by
        unfold rd
        rw [hw]
        rfl
      have hLz : Lz 0 = L0 := by
        unfold Lz
        rw [er, hL]
      have h4 := hiLz0
      rw [hiFcZero s _ w hw (by omega) (by omega), hLz, initX0Ones w hw]
      unfold L0 ones0
      norm_num
    obtain ⟨i, hi⟩ := hiMainPred hb htn hm e
    have hit := (hiNextLt hi).1
    have hai : isMain i := hi.1
    have hzt : zc t = 0 := ho.2.2
    have hhi : (rd i).h = .blank := by
      rcases hiH hb (show i < n by omega) hai with h | h
      · have := (hiZcNext hi).1 h
        omega
      · exact h
    obtain ⟨t0, m, ei, hR, -⟩ := hiDecomp hb (show i ≤ n by omega) hai
    have ho0 : originPt t0 := hR.1
    have IH0 : Lz t0 < 4 * Fc s n (9999 * Lz t0 / 10000) := ih t0 (by omega) ho0 (by omega)
    have hm0 : isMain t0 := ho0.2.1
    have HX := hiL hb (show t0 ≤ n by omega) hm0
    subst ei
    have hs1 : 1 ≤ s := by omega
    by_cases hm6 : 6 ≤ m
    · have F31 := high31 s n t0 m hR hm6 (by omega) hb hs
      have hbm : bounded (t0 + m) := hiBnd hb (by omega)
      obtain ⟨r1, r2, -⟩ := high28 t0 m hR hm6 hbm
      obtain ⟨n1, n2⟩ := high28Next t0 m t hR hm6 hi hbt
      have ham : isMain (t0 + m) := hi.1
      have HL := hiL hb (show t0 + m ≤ n by omega) ham
      have hrun : ∀ k, 25000 * Kz (t0 + m) + 2 * Lz (t0 + m) ≤ 10000 * k →
          10000 * k < 25000 * Kz (t0 + m) + 9998 * Lz (t0 + m) →
          zTestBit (Gv s n) (s + k) = true :=
        fun k ↦ hiRunLongBlank hR hm6 hhi hi htn hb hs
      have h18 := (hi18 hbt hi).1
      rw [hiM] at h18
      generalize Lz (t0 + m) = L at *
      generalize Kz (t0 + m) = K at *
      obtain ⟨g1, g2⟩ := h18
      obtain ⟨u, hu⟩ : ∃ u, u = (25000 * K + 2 * L) / 10000 + 1 := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = min ((25000 * K + 9998 * L) / 10000) (9999 * Lz t / 10000) :=
        ⟨_, rfl⟩
      have B1 : 25000 * K + 2 * L < 10000 * u ∧ 10000 * u ≤ 25000 * K + 2 * L + 10000 := by
        omega
      have B2 : 10000 * y ≤ 25000 * K + 9998 * L := by
        have h : y ≤ (25000 * K + 9998 * L) / 10000 := hy ▸ min_le_left _ _
        omega
      have B3 : y ≤ 9999 * Lz t / 10000 := hy ▸ min_le_right _ _
      have B4 : u + 9990 * L / 10000 ≤ y := by
        rw [hy]
        refine le_min (by omega) (by omega)
      have F1 : Fc s n (9999 * L / 10000) + (y - u) ≤ Fc s n y :=
        hiFBits hs1 (by omega) (by omega) (by omega)
          (fun k k1 k2 ↦ hrun k (by omega) (by omega))
      have Gm := hiFMono s n B3
      have B5 : 9990 * L ≤ 10000 * (9990 * L / 10000) + 10000 := by omega
      omega
    · have N := high27Next t0 m t hR (by omega) hi hbt
      have hmt : t0 + m + 1 ≤ n := by omega
      have hc2 : ((rd t0).h = .S ∧ t0 + 1 ≤ n) ∨ ∃ j, nextMain t0 j ∧ j ≤ n := by
        cases m with
        | zero => exact Or.inr ⟨t, hi, htn⟩
        | succ m' =>
          have h := (hiRunAt hR (show 0 < m' + 1 by omega)).2
          exact Or.inl ⟨h, by omega⟩
      have U2 := hiRun2 (s := s) ho0 hc2 hb hs
      obtain ⟨N1, N2⟩ := hiAbsElimLt (by norm_num) N
      have UB : m ≠ 1 → onesBetween s n (Lz t0) (tC m) (tL (m + 1)) :=
        fun h ↦ hiRunBlank hR (by omega) h hhi hi htn hb hs
      have hx : 9999 * Lz t - 10000 < 10000 * (9999 * Lz t / 10000) ∧
          10000 * (9999 * Lz t / 10000) ≤ 9999 * Lz t := by omega
      generalize 9999 * Lz t / 10000 = x at hx ⊢
      have H0x : 9999 * Lz t0 - 10000 < 10000 * (9999 * Lz t0 / 10000) ∧
          10000 * (9999 * Lz t0 / 10000) ≤ 9999 * Lz t0 := by omega
      generalize 9999 * Lz t0 / 10000 = x0 at H0x IH0
      have R1 : 1 ≤ m → SRun t0 1 := fun h ↦ hiRunLe h hR
      have R2 : 2 ≤ m → SRun t0 2 := fun h ↦ hiRunLe h hR
      have U1 : 1 ≤ m → onesBetween s n (Lz t0) (tL 0) (tA 0) :=
        fun h ↦ hiRun1 (R1 h) (by omega) hb hs
      have U3 : 2 ≤ m → onesBetween s n (Lz t0) (tL 1) (tL 2) :=
        fun h ↦ hiRun3 (R2 h) (by omega) hb hs
      clear hi R1 R2 hc2 N
      generalize Lz t0 = X at *
      have hX0 : 0 ≤ X := by omega
      have hx0lo : x0 ≤ hiLo X 512 := by
        obtain ⟨p1, -⟩ := hiLoSpec X 512
        omega
      have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hcases with rfl | rfl | hcases
      · change -(512 * X) < (512 * Lz t - 2432 * X) * 10000 at N1
        change (512 * Lz t - 2432 * X) * 10000 < 512 * X at N2
        change onesBetween s n X 1920 2432 at U2
        obtain ⟨p1, p2⟩ := hiLoSpec X 1920
        obtain ⟨q1, -⟩ := hiHiSpec X 2432
        have G2 := hiFCut (x := x0) (y := x) U2 hs1 hX0 (by decide) (by omega) (by omega)
          (by omega)
        omega
      · have V1 := U1 le_rfl
        change -(512 * X) < (512 * Lz t - 4352 * X) * 10000 at N1
        change (512 * Lz t - 4352 * X) * 10000 < 512 * X at N2
        change onesBetween s n X 1920 2432 at U2
        change onesBetween s n X 512 1152 at V1
        have G1 := hiFFull (x := x0) V1 hs1 HX (by decide) (by decide) hx0lo
        have G2 := hiFFull (x := hiHi X 1152) U2 hs1 HX (by decide) (by decide)
          (hiHiLo (by decide) hX0)
        have hy : hiHi X 2432 ≤ x := by
          obtain ⟨-, q2⟩ := hiHiSpec X 2432
          omega
        have Gm := hiFMono s n hy
        omega
      · have V1 := U1 (by omega)
        have V3 := U3 (by omega)
        have VB := UB (by omega)
        change onesBetween s n X 1920 2432 at U2
        change onesBetween s n X 512 1152 at V1
        change onesBetween s n X 2432 4352 at V3
        have G1 := hiFFull (x := x0) V1 hs1 HX (by decide) (by decide) hx0lo
        have G2 := hiFFull (x := hiHi X 1152) U2 hs1 HX (by decide) (by decide)
          (hiHiLo (by decide) hX0)
        have G3 := hiFFull (x := hiHi X 2432) V3 hs1 HX (by decide) (by decide)
          (hiHiLo (by decide) hX0)
        rcases hcases with rfl | rfl | rfl | rfl
        · change -(512 * X) < (512 * Lz t - 13472 * X) * 10000 at N1
          change (512 * Lz t - 13472 * X) * 10000 < 512 * X at N2
          change onesBetween s n X 9120 13472 at VB
          obtain ⟨p1, p2⟩ := hiLoSpec X 9120
          obtain ⟨q1, -⟩ := hiHiSpec X 13472
          have GB := hiFCut (x := hiHi X 4352) (y := x) VB hs1 hX0 (by decide)
            (hiHiLo (by decide) hX0) (by omega) (by omega)
          omega
        · change -(512 * X) < (512 * Lz t - 29792 * X) * 10000 at N1
          change (512 * Lz t - 29792 * X) * 10000 < 512 * X at N2
          change onesBetween s n X 16320 29792 at VB
          obtain ⟨p1, p2⟩ := hiLoSpec X 16320
          obtain ⟨q1, -⟩ := hiHiSpec X 29792
          have GB := hiFCut (x := hiHi X 4352) (y := x) VB hs1 hX0 (by decide)
            (hiHiLo (by decide) hX0) (by omega) (by omega)
          omega
        · change -(512 * X) < (512 * Lz t - 80312 * X) * 10000 at N1
          change (512 * Lz t - 80312 * X) * 10000 < 512 * X at N2
          change onesBetween s n X 50520 80312 at VB
          obtain ⟨p1, p2⟩ := hiLoSpec X 50520
          obtain ⟨q1, -⟩ := hiHiSpec X 80312
          have GB := hiFCut (x := hiHi X 4352) (y := x) VB hs1 hX0 (by decide)
            (hiHiLo (by decide) hX0) (by omega) (by omega)
          omega
        · change -(512 * X) < (512 * Lz t - 192032 * X) * 10000 at N1
          change (512 * Lz t - 192032 * X) * 10000 < 512 * X at N2
          change onesBetween s n X 111720 192032 at VB
          obtain ⟨p1, p2⟩ := hiLoSpec X 111720
          obtain ⟨q1, -⟩ := hiHiSpec X 192032
          have GB := hiFCut (x := hiHi X 4352) (y := x) VB hs1 hX0 (by decide)
            (hiHiLo (by decide) hX0) (by omega) (by omega)
          omega

private theorem hiPartial {s : ℤ} {n t z : ℕ} (hR : SRun t z) (hz1 : 1 ≤ z) (hz5 : z ≤ 5)
    (hn : t + z ≤ n) (hb : bounded n) (hs : (n : ℤ) + 2 ≤ s) :
    partialCount z * Lz t < 100 * Fc s n (9999 * Lz (t + z) / 10000) := by
  have ho : originPt t := hR.1
  have R1 : SRun t 1 := hiRunLe hz1 hR
  obtain ⟨hm0, hh0⟩ := hiRunAt hR (show 0 < z by omega)
  rw [Nat.add_zero] at hm0 hh0
  have hc : ((rd t).h = .S ∧ t + 1 ≤ n) ∨ ∃ j, nextMain t j ∧ j ≤ n :=
    Or.inl ⟨hh0, by omega⟩
  have IH0 := high30 s n t ho (by omega) hb hs
  have HX := hiL hb (show t ≤ n by omega) hm0
  obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := hiEnd (l := (tab z).1) (k := (tab z).2) rfl hR (by omega) hb hn
  have U1 := hiRun1 (s := s) R1 (by omega) hb hs
  have U2 := hiRun2 (s := s) ho hc hb hs
  have U3 : 2 ≤ z → onesBetween s n (Lz t) (tL 1) (tL 2) :=
    fun h ↦ hiRun3 (hiRunLe h hR) (by omega) hb hs
  have U4 : 3 ≤ z → onesBetween s n (Lz t) (tL 2) (tA 2) :=
    fun h ↦ hiRun4 (hiRunLe h hR) (by omega) hb hs
  have U5 : 3 ≤ z → onesBetween s n (Lz t) (tC 2) (tA 3) :=
    fun h ↦ hiRun5 (hiRunLe h hR) (by omega) hb hs
  have U6 : 4 ≤ z → onesBetween s n (Lz t) (tL 3) (tC 3) :=
    fun h ↦ hiRun6 (hiRunLe h hR) (by omega) hb hs
  have U7 : 4 ≤ z → onesBetween s n (Lz t) (tC 3) (tL 4) :=
    fun h ↦ hiRun7 (hiRunLe h hR) (by omega) hb hs
  have U8 : 5 ≤ z → onesBetween s n (Lz t) (tL 4) (tA 4) :=
    fun h ↦ hiRun8 (hiRunLe h hR) (by omega) hb hs
  have U9 : 5 ≤ z → onesBetween s n (Lz t) (tC 4) (tA 5) :=
    fun h ↦ hiRun9 (hiRunLe h hR) (by omega) hb hs
  have hs1 : 1 ≤ s := by omega
  have hx : 9999 * Lz (t + z) - 10000 < 10000 * (9999 * Lz (t + z) / 10000) ∧
      10000 * (9999 * Lz (t + z) / 10000) ≤ 9999 * Lz (t + z) := by omega
  generalize 9999 * Lz (t + z) / 10000 = x at hx ⊢
  have H0x : 9999 * Lz t - 10000 < 10000 * (9999 * Lz t / 10000) ∧
      10000 * (9999 * Lz t / 10000) ≤ 9999 * Lz t := by omega
  generalize 9999 * Lz t / 10000 = x0 at H0x IH0
  clear hR R1
  generalize Lz t = X at *
  have hX0 : 0 ≤ X := by omega
  change onesBetween s n X 512 1152 at U1
  change onesBetween s n X 1920 2432 at U2
  have hx0lo : x0 ≤ hiLo X 512 := by
    obtain ⟨p1, -⟩ := hiLoSpec X 512
    omega
  have G1 := hiFFull (x := x0) U1 hs1 HX (by decide) (by decide) hx0lo
  have hcases : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
  rcases hcases with rfl | hcases
  · rw [hiTab1] at a1 a2
    change 249 * X < 100 * Fc s n x
    obtain ⟨p1, p2⟩ := hiLoSpec X 1920
    obtain ⟨q1, -⟩ := hiHiSpec X 2432
    have G2 := hiFCut (x := hiHi X 1152) (y := x) U2 hs1 hX0 (by decide)
      (hiHiLo (by decide) hX0) (by omega) (by omega)
    omega
  have G2 := hiFFull (x := hiHi X 1152) U2 hs1 HX (by decide) (by decide)
    (hiHiLo (by decide) hX0)
  have W3 := U3 (by omega)
  change onesBetween s n X 2432 4352 at W3
  rcases hcases with rfl | hcases
  · rw [hiTab2] at a1 a2
    change 624 * X < 100 * Fc s n x
    obtain ⟨p1, p2⟩ := hiLoSpec X 2432
    obtain ⟨q1, -⟩ := hiHiSpec X 4352
    have G3 := hiFCut (x := hiHi X 2432) (y := x) W3 hs1 hX0 (by decide)
      (hiHiLo (by decide) hX0) (by omega) (by omega)
    omega
  have G3 := hiFFull (x := hiHi X 2432) W3 hs1 HX (by decide) (by decide)
    (hiHiLo (by decide) hX0)
  have W4 := U4 (by omega)
  have W5 := U5 (by omega)
  change onesBetween s n X 4352 5472 at W4
  change onesBetween s n X 9120 9792 at W5
  have G4 := hiFFull (x := hiHi X 4352) W4 hs1 HX (by decide) (by decide)
    (hiHiLo (by decide) hX0)
  have G5 := hiFFull (x := hiHi X 5472) W5 hs1 HX (by decide) (by decide)
    (hiHiLo (by decide) hX0)
  rcases hcases with rfl | hcases
  · rw [hiTab3] at a1 a2
    change 974 * X < 100 * Fc s n x
    have hy : hiHi X 9792 ≤ x := by
      obtain ⟨-, q2⟩ := hiHiSpec X 9792
      omega
    have Gm := hiFMono s n hy
    omega
  have W6 := U6 (by omega)
  have W7 := U7 (by omega)
  change onesBetween s n X 13472 16320 at W6
  change onesBetween s n X 16320 29792 at W7
  have G6 := hiFFull (x := hiHi X 9792) W6 hs1 HX (by decide) (by decide)
    (hiHiLo (by decide) hX0)
  rcases hcases with rfl | rfl
  · rw [hiTab4] at a1 a2
    change 4161 * X < 100 * Fc s n x
    obtain ⟨p1, p2⟩ := hiLoSpec X 16320
    obtain ⟨q1, -⟩ := hiHiSpec X 29792
    have G7 := hiFCut (x := hiHi X 16320) (y := x) W7 hs1 hX0 (by decide)
      (hiHiLo (by decide) hX0) (by omega) (by omega)
    omega
  have G7 := hiFFull (x := hiHi X 16320) W7 hs1 HX (by decide) (by decide)
    (hiHiLo (by decide) hX0)
  have W8 := U8 le_rfl
  have W9 := U9 le_rfl
  change onesBetween s n X 29792 30312 at W8
  change onesBetween s n X 50520 67032 at W9
  rw [hiTab5] at a1 a2
  change 7487 * X < 100 * Fc s n x
  have G8 := hiFFull (x := hiHi X 29792) W8 hs1 HX (by decide) (by decide)
    (hiHiLo (by decide) hX0)
  have G9 := hiFFull (x := hiHi X 30312) W9 hs1 HX (by decide) (by decide)
    (hiHiLo (by decide) hX0)
  have hy : hiHi X 67032 ≤ x := by
    obtain ⟨-, q2⟩ := hiHiSpec X 67032
    omega
  have Gm := hiFMono s n hy
  omega

theorem high32Partial (s : ℤ) (n t z : ℕ) :
    SRun t z → 1 ≤ z → z ≤ 5 → t + z + 2 ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      partialCount z * Lz t < 100 * Fc s n (9999 * Lz (t + z) / 10000) :=
  fun hR hz1 hz5 hn hb hs ↦ hiPartial hR hz1 hz5 (by omega) hb hs

theorem high30Main (s : ℤ) (n i : ℕ) :
    isMain i → i ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      Lz i < 4 * Fc s n (9999 * Lz i / 10000) := by
  intro hm hi hb hs
  obtain ⟨t, z, ei, hR, -⟩ := hiDecomp hb hi hm
  have ho : originPt t := hR.1
  by_cases e : z = 0
  · subst e
    rw [Nat.add_zero] at ei
    subst ei
    exact high30 s n i ho hi hb hs
  subst ei
  by_cases h6 : 6 ≤ z
  · have F := high31 s n t z hR h6 hi hb hs
    have HL := hiL hb hi hm
    omega
  · have F := hiPartial (s := s) hR (by omega) (by omega) hi hb hs
    have hmt : isMain t := ho.2.1
    have HX := hiL hb (show t ≤ n by omega) hmt
    obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := hiEnd (l := (tab z).1) (k := (tab z).2) rfl hR (by omega) hb hi
    have hcases : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [hiTab1] at a1 a2
      change 249 * Lz t < _ at F
      omega
    · rw [hiTab2] at a1 a2
      change 624 * Lz t < _ at F
      omega
    · rw [hiTab3] at a1 a2
      change 974 * Lz t < _ at F
      omega
    · rw [hiTab4] at a1 a2
      change 4161 * Lz t < _ at F
      omega
    · rw [hiTab5] at a1 a2
      change 7487 * Lz t < _ at F
      omega

theorem high32Scale (i i' : ℕ) :
    bounded i' → nextMain i i' → originPt i' →
      209 * Lz i' < 1000 * Lz i ∧ 100 * Lz i < 56 * Lz i' := by
  intro hb hn _
  have hlt := (hiNextLt hn).1
  have hm : isMain i := hn.1
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := hiSize hb (Nat.le_of_lt hlt) hm
  obtain ⟨l1, l2⟩ := hiLamAll (zc i)
  have q := hiRatio (a := 240) (c := 600) hb (Nat.le_of_lt hlt) hm l1 l2
  have h18 := (hi18 hb hn).1
  exact ⟨by omega, by omega⟩

theorem high32 (s : ℤ) (n t : ℕ) :
    originPt t → t ≠ 0 → t ≤ n → bounded n → (n : ℤ) + 2 ≤ s →
      49 * Lz t < 1000 * Fc s n (6 * Lz t / 10) := by
  intro ho ht htn hb hs
  have hm : isMain t := ho.2.1
  have hbt : bounded t := hiBnd hb htn
  obtain ⟨i, hi⟩ := hiMainPred hb htn hm ht
  have hit := (hiNextLt hi).1
  have hai : isMain i := hi.1
  have F := high30Main s n i hai (by omega) hb hs
  obtain ⟨c1, c2⟩ := high32Scale i t hbt hi ho
  have hy : 9999 * Lz i / 10000 ≤ 6 * Lz t / 10 := by
    have HL := hiL hb (show i ≤ n by omega) hai
    omega
  have Gm := hiFMono s n hy
  omega

end BusyBeaver.BB6.W28
