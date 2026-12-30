module

public import BusyBeaver.BB6.W28.PrefixData

@[expose] public section

namespace BusyBeaver.BB6.W28

def sfirst : SStart := ⟨6, sofInt 6, .S, 5, false⟩

def sj (z : SStart) : ℤ := if z.aux then 0 else 2

def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k m.succ

theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

def forceInt {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => forceNat n fun n ↦ k (.ofNat n)
  | .negSucc n => forceNat n fun n ↦ k (.negSucc n)

theorem forceInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z <;> simp only [forceInt, forceNat_eq]

def forceWord {α : Type} : Sparse → (Sparse → α) → α
  | [], k => k []
  | (g, s) :: t, k => forceNat g fun g ↦ forceWord t fun t ↦ k ((g, s) :: t)

theorem forceWord_eq {α : Type} (l : Sparse) (k : Sparse → α) : forceWord l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    simp only [forceWord, forceNat_eq, ih]

def forceStart {α : Type} (z : SStart) (k : SStart → α) : α :=
  forceInt z.M fun M ↦ forceInt z.p fun p ↦ forceWord z.A fun A ↦ k ⟨M, A, z.h, p, z.aux⟩

theorem forceStart_eq {α : Type} (z : SStart) (k : SStart → α) : forceStart z k = k z := by
  simp only [forceStart, forceInt_eq, forceWord_eq]

def siter : ℕ → SStart → Option SStart
  | 0, z => some z
  | n + 1, z =>
    match snext z with
    | some z' => forceStart z' (siter n)
    | none => none

def rowOk (z : SStart) (c : ℤ) : Bool :=
  decide (z.A.length ≤ 1000) && decide ((sx z).length ≤ 1000) && spos z.A &&
    decide (|c| < 1000) &&
    (match sr z with
    | some r => decide (r < 1000)
    | none => false) &&
    (z.aux ||
      (decide (z.p = z.M - 1) && sleb (spw (z.M - 5)) z.A && sleb (spw (sL z - 4)) (sx z) &&
        sleb (sx z) (spw (sL z))))

def srun : ℕ → ℤ → SStart → Option (ℤ × SStart)
  | 0, c, z => some (c, z)
  | n + 1, c, z =>
    if rowOk z c then
      match snext z, sr z with
      | some z', some r => forceInt (c + r - sj z') fun c' ↦ forceStart z' (srun n c')
      | _, _ => none
    else none

def originOk (z : SStart) : Bool :=
  !z.aux && decide (z.h = .S) && spos z.A &&
    decide (sL z = 15546348936670800582926032451279) &&
    decide (sK z = 23319523405006200874389048676890) &&
    decide (spi (9999 * sL z / 10000) (sx z) = 8742546176177142889167185949213) &&
    decide (10 ^ 31 < sL z) &&
    decide (|2 * sK z - 3 * sL z| < 1000) &&
    decide (35 * sL z < 100 * spi (9999 * sL z / 10000) (sx z)) &&
    sltb (sx z) (spw (sL z)) &&
    decide (stop (sx z) ≤ sL z) &&
    decide ((sx z).length ≤ 1000)

def endOk (z : SStart) (c : ℤ) : Bool :=
  !z.aux && decide (z.h = .blank) && decide ((sx z).length = 689) && decide (c = 104)

theorem siter_50 : siter 50 sfirst = some prefix50 := by decide +kernel

theorem siter_80 : siter 30 prefix50 = some prefix80 := by decide +kernel

theorem srun_100 : srun 20 0 prefix80 = some (20, prefix100) := by decide +kernel

theorem srun_120 : srun 20 20 prefix100 = some (23, prefix120) := by decide +kernel

theorem srun_140 : srun 20 23 prefix120 = some (40, prefix140) := by decide +kernel

theorem srun_160 : srun 20 40 prefix140 = some (71, prefix160) := by decide +kernel

theorem srun_180 : srun 20 71 prefix160 = some (104, prefix180) := by decide +kernel

theorem rowOk_180 : rowOk prefix180 104 = true := by decide +kernel

theorem endOk_180 : endOk prefix180 104 = true := by decide +kernel

theorem originOk_80 : originOk prefix80 = true := by decide +kernel

theorem readingFromFirst_succ (n : ℕ) :
    readingFromFirst (n + 1) = (readingFromFirst n).bind next := rfl

theorem reading_succ (i : ℕ) : reading (i + 1) = (reading i).bind next := rfl

theorem posC_succ (i : ℕ) :
    posC (i + 1) =
      match posC i, reading i, reading (i + 1) with
      | some c, some z, some z' => (stR z).map fun r ↦ c + r - stJ z'
      | _, _, _ => none := rfl

theorem siter_sound (n : ℕ) (z z' : SStart) (k : ℕ) (hk : readingFromFirst k = some (sdenote z))
    (h : siter n z = some z') : readingFromFirst (k + n) = some (sdenote z') := by
  induction n generalizing z k with
  | zero =>
    obtain rfl := Option.some.inj h
    exact hk
  | succ n ih =>
    rw [siter] at h
    cases hs : snext z with
    | none => simp [hs] at h
    | some y =>
      rw [hs] at h
      dsimp only at h
      rw [forceStart_eq] at h
      rw [show k + (n + 1) = k + 1 + n by omega]
      refine ih y (k + 1) ?_ h
      rw [readingFromFirst_succ, hk]
      exact snext_sound z y hs

def Row (i : ℕ) : Prop :=
  ∃ z c, reading i = some (sdenote z) ∧ posC i = some c ∧ rowOk z c = true

theorem srun_sound (n : ℕ) (c c' : ℤ) (z z' : SStart) (i : ℕ)
    (hz : reading i = some (sdenote z)) (hc : posC i = some c)
    (h : srun n c z = some (c', z')) :
    reading (i + n) = some (sdenote z') ∧ posC (i + n) = some c' ∧ ∀ j < n, Row (i + j) := by
  induction n generalizing c z i with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hz, hc, fun j hj ↦ absurd hj j.not_lt_zero⟩
  | succ n ih =>
    rw [srun] at h
    split_ifs at h with hok
    cases hs : snext z with
    | none => simp [hs] at h
    | some y =>
      cases hr : sr z with
      | none => simp [hs, hr] at h
      | some r =>
        rw [hs, hr] at h
        dsimp only at h
        rw [forceInt_eq, forceStart_eq] at h
        have hy : reading (i + 1) = some (sdenote y) := by
          rw [reading_succ, hz]
          exact snext_sound z y hs
        have hcy : posC (i + 1) = some (c + r - sj y) := by
          rw [posC_succ, hc, hz, hy]
          dsimp only
          rw [sr_spec z r hr]
          rfl
        obtain ⟨h₁, h₂, h₃⟩ := ih _ _ _ hy hcy h
        rw [show i + (n + 1) = i + 1 + n by omega]
        refine ⟨h₁, h₂, fun j hj ↦ ?_⟩
        cases j with
        | zero => exact ⟨z, c, hz, hc, hok⟩
        | succ j =>
          rw [show i + (j + 1) = i + 1 + j by omega]
          exact h₃ j (by omega)

theorem readingFromFirst_zero_sfirst : readingFromFirst 0 = some (sdenote sfirst) := by
  simp only [readingFromFirst, firstStart, sdenote, sfirst, sval_sofInt]

theorem reading_zero : reading 0 = some (sdenote prefix80) := by
  have e : reading 0 = readingFromFirst (0 + 50 + 30) := rfl
  rw [e]
  exact siter_sound _ _ _ _ (siter_sound _ _ _ 0 readingFromFirst_zero_sfirst siter_50) siter_80

theorem window_data :
    (∀ i ≤ 100, Row i) ∧ reading 100 = some (sdenote prefix180) ∧ posC 100 = some 104 := by
  obtain ⟨r₁, c₁, w₁⟩ := srun_sound _ _ _ _ _ 0 reading_zero rfl srun_100
  obtain ⟨r₂, c₂, w₂⟩ := srun_sound _ _ _ _ _ _ r₁ c₁ srun_120
  obtain ⟨r₃, c₃, w₃⟩ := srun_sound _ _ _ _ _ _ r₂ c₂ srun_140
  obtain ⟨r₄, c₄, w₄⟩ := srun_sound _ _ _ _ _ _ r₃ c₃ srun_160
  obtain ⟨r₅, c₅, w₅⟩ := srun_sound _ _ _ _ _ _ r₄ c₄ srun_180
  refine ⟨fun i hi ↦ ?_, r₅, c₅⟩
  by_cases h₁ : i < 20
  · simpa only [Nat.zero_add] using w₁ i h₁
  by_cases h₂ : i < 40
  · have := w₂ (i - 20) (by omega)
    rwa [show 0 + 20 + (i - 20) = i by omega] at this
  by_cases h₃ : i < 60
  · have := w₃ (i - 40) (by omega)
    rwa [show 0 + 20 + 20 + (i - 40) = i by omega] at this
  by_cases h₄ : i < 80
  · have := w₄ (i - 60) (by omega)
    rwa [show 0 + 20 + 20 + 20 + (i - 60) = i by omega] at this
  by_cases h₅ : i < 100
  · have := w₅ (i - 80) (by omega)
    rwa [show 0 + 20 + 20 + 20 + 20 + (i - 80) = i by omega] at this
  · obtain rfl : i = 100 := by omega
    exact ⟨prefix180, 104, r₅, c₅, rowOk_180⟩

theorem rowOk_spec (z : SStart) (c : ℤ) (h : rowOk z c = true) :
    z.A.length ≤ 1000 ∧ (sx z).length ≤ 1000 ∧ 0 < sval z.A ∧ |c| < 1000 ∧
      (∃ r, sr z = some r ∧ r < 1000) ∧
      (z.aux = false → z.p = z.M - 1 ∧ pow2 (z.M - 5) ≤ sval z.A ∧
        pow2 (sL z - 4) ≤ sval (sx z) ∧ sval (sx z) ≤ pow2 (sL z)) := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, spos_iff] at h
  obtain ⟨⟨⟨⟨⟨hA, hx⟩, hpos⟩, hc⟩, hr⟩, hm⟩ := h
  refine ⟨hA, hx, hpos, hc, ?_, fun ha ↦ ?_⟩
  · cases hs : sr z with
    | none => simp [hs] at hr
    | some r =>
      rw [hs] at hr
      exact ⟨r, rfl, of_decide_eq_true hr⟩
  · rw [ha, Bool.false_or] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, sleb_iff, sval_spw] at hm
    obtain ⟨⟨⟨hp, h₁⟩, h₂⟩, h₃⟩ := hm
    exact ⟨hp, h₁, h₂, h₃⟩

theorem origin_spec :
    prefix80.aux = false ∧ prefix80.h = .S ∧ 0 < sval prefix80.A ∧
      sL prefix80 = 15546348936670800582926032451279 ∧
      sK prefix80 = 23319523405006200874389048676890 ∧
      spi (9999 * sL prefix80 / 10000) (sx prefix80) = 8742546176177142889167185949213 ∧
      10 ^ 31 < sL prefix80 ∧ |2 * sK prefix80 - 3 * sL prefix80| < 1000 ∧
      35 * sL prefix80 < 100 * spi (9999 * sL prefix80 / 10000) (sx prefix80) ∧
      sval (sx prefix80) < pow2 (sL prefix80) ∧ stop (sx prefix80) ≤ sL prefix80 ∧
      (sx prefix80).length ≤ 1000 := by
  have h := originOk_80
  simp only [originOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, spos_iff,
    sltb_iff, sval_spw] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, h₁₀⟩, h₁₁⟩, h₁₂⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩

theorem reading_from_first_earlier (k n : ℕ) (z : ReadingStart)
    (h : readingFromFirst (n + k) = some z) : ∃ y, readingFromFirst n = some y := by
  induction k generalizing z with
  | zero => exact ⟨z, h⟩
  | succ k ih =>
    rw [← Nat.add_assoc, readingFromFirst_succ] at h
    obtain ⟨y, hy, _⟩ := Option.bind_eq_some_iff.1 h
    exact ih y hy

theorem next_some (z z' : ReadingStart) (h : next z = some z') :
    startOk z = true ∧ ∃ o, read z = some o := by
  unfold next at h
  split_ifs at h with hok
  obtain ⟨o, ho, _⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨hok, o, ho⟩

theorem stop_nonneg (l : Sparse) : -1 ≤ stop l := by
  induction l with
  | nil => exact le_rfl
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    have : (0 : ℤ) ≤ g := Int.natCast_nonneg g
    simp only [stop]
    omega

theorem sterms_bound (l : Sparse) (o : ℤ) : ∀ c ∈ sterms o l, o ≤ c.2 ∧ c.2 ≤ o + stop l := by
  induction l generalizing o with
  | nil => simp [sterms]
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    have hg : (0 : ℤ) ≤ g := Int.natCast_nonneg g
    have ht := stop_nonneg t
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · change o ≤ o + (g : ℤ) ∧ o + (g : ℤ) ≤ o + (g + 1 + stop t)
      omega
    · have := ih (o + g + 1) c hc
      simp only [stop]
      omega

theorem prefix_first_reading : readingFromFirst 0 = some ⟨6, 6, .S, 5, false⟩ := rfl

theorem prefix_readings_defined (n : ℕ) (hn : n ≤ 180) : ∃ z, readingFromFirst n = some z := by
  refine reading_from_first_earlier (180 - n) n (sdenote prefix180) ?_
  rw [Nat.add_sub_cancel' hn]
  exact window_data.2.1

theorem prefix_steps (n : ℕ) (hn : n < 180) :
    ∃ z o z', readingFromFirst n = some z ∧ startOk z = true ∧ read z = some o ∧
      next z = some z' ∧ readingFromFirst (n + 1) = some z' := by
  obtain ⟨z', h'⟩ := prefix_readings_defined (n + 1) hn
  have h := h'
  rw [readingFromFirst_succ] at h
  obtain ⟨z, hz, hnext⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hok, o, ho⟩ := next_some z z' hnext
  exact ⟨z, o, z', hz, hok, ho, hnext, h'⟩

theorem prefix_origin :
    ∃ z, reading 0 = some z ∧ z.aux = false ∧ z.h = .S ∧
      stL z = 15546348936670800582926032451279 ∧
      stK z = 23319523405006200874389048676890 ∧
      piT (9999 * stL z / 10000) (stX z) = 8742546176177142889167185949213 := by
  obtain ⟨haux, hh, hpos, hL, hK, hpi, _⟩ := origin_spec
  refine ⟨sdenote prefix80, reading_zero, haux, hh, ?_⟩
  rw [sL_spec _ hpos, sK_spec _ hpos, sx_spec _ hpos, ← spi_spec]
  exact ⟨hL, hK, hpi⟩

theorem prefix_origin_bounds :
    ∃ z, reading 0 = some z ∧ 10 ^ 31 < stL z ∧ |2 * stK z - 3 * stL z| < 1000 ∧
      35 * stL z < 100 * piT (9999 * stL z / 10000) (stX z) ∧
      pow2 (stL z - 4) ≤ stX z ∧ stX z < pow2 (stL z) := by
  obtain ⟨haux, _, hpos, _, _, _, hB, hD, hpc, hx, _⟩ := origin_spec
  obtain ⟨z, c, hz, _, hok⟩ := window_data.1 0 (by norm_num)
  have e : sdenote z = sdenote prefix80 := Option.some.inj (hz.symm.trans reading_zero)
  obtain ⟨_, _, hposz, _, _, hm⟩ := rowOk_spec z c hok
  have hauxz : z.aux = false := (congrArg ReadingStart.aux e).trans haux
  have hlow := (hm hauxz).2.2.1
  rw [← sL_spec z hposz, ← sx_spec z hposz, e, sL_spec _ hpos, sx_spec _ hpos] at hlow
  refine ⟨sdenote prefix80, reading_zero, ?_⟩
  rw [sL_spec _ hpos, sK_spec _ hpos, sx_spec _ hpos, ← spi_spec]
  exact ⟨hB, hD, hpc, hlow, hx⟩

theorem prefix_window (i : ℕ) (hi : i ≤ 100) :
    ∃ z r c, reading i = some z ∧ stR z = some r ∧ r < 1000 ∧ posC i = some c ∧ |c| < 1000 := by
  obtain ⟨z, c, hz, hc, hok⟩ := window_data.1 i hi
  obtain ⟨_, _, _, hc', ⟨r, hr, hr'⟩, _⟩ := rowOk_spec z c hok
  exact ⟨sdenote z, r, c, hz, sr_spec z r hr, hr', hc, hc'⟩

theorem prefix_terms (i : ℕ) (hi : i ≤ 100) :
    ∃ z lA lx, reading i = some z ∧
      lA.length ≤ 1000 ∧ (∀ c ∈ lA, 0 ≤ c.2) ∧ z.A = signedSum lA ∧
      lx.length ≤ 1000 ∧ (∀ c ∈ lx, 0 ≤ c.2) ∧ stX z = signedSum lx := by
  obtain ⟨z, c, hz, _, hok⟩ := window_data.1 i hi
  obtain ⟨hA, hx, hpos, _⟩ := rowOk_spec z c hok
  refine ⟨sdenote z, sterms 0 z.A, sterms 0 (sx z), hz, ?_⟩
  rw [length_sterms, length_sterms, signedSum_sterms_zero, signedSum_sterms_zero, sx_spec _ hpos]
  exact ⟨hA, sterms_nonneg _ _ le_rfl, rfl, hx, sterms_nonneg _ _ le_rfl, rfl⟩

theorem prefix_main (i : ℕ) (z : ReadingStart) (hi : i ≤ 100) (h : reading i = some z)
    (haux : z.aux = false) :
    z.p = z.M - 1 ∧ pow2 (z.M - 5) ≤ z.A ∧
      pow2 (stL z - 4) ≤ stX z ∧ stX z ≤ pow2 (stL z) := by
  obtain ⟨y, c, hy, _, hok⟩ := window_data.1 i hi
  obtain rfl : z = sdenote y := Option.some.inj (h.symm.trans hy)
  obtain ⟨_, _, hpos, _, _, hm⟩ := rowOk_spec y c hok
  obtain ⟨hp, hA, hlow, hhigh⟩ := hm haux
  rw [sL_spec _ hpos, sx_spec _ hpos]
  exact ⟨hp, hA, hlow, hhigh⟩

theorem prefix_reading_100 :
    ∃ z l, reading 100 = some z ∧ z.aux = false ∧ z.h = .blank ∧ posC 100 = some 104 ∧
      l.length = 689 ∧ (∀ c ∈ l, 0 ≤ c.2) ∧ stX z = signedSum l := by
  obtain ⟨_, hr, hc⟩ := window_data
  have h := endOk_180
  simp only [endOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨haux, hh⟩, hlen⟩, _⟩ := h
  have hpos := (rowOk_spec _ _ rowOk_180).2.2.1
  refine ⟨sdenote prefix180, sterms 0 (sx prefix180), hr, haux, hh, hc, ?_,
    sterms_nonneg _ _ le_rfl, ?_⟩
  · rw [length_sterms, hlen]
  · rw [signedSum_sterms_zero, sx_spec _ hpos]

theorem prefix_origin_terms :
    ∃ z l, reading 0 = some z ∧ l.length ≤ 1000 ∧ (∀ c ∈ l, 0 ≤ c.2 ∧ c.2 ≤ stL z) ∧
      stX z = signedSum l := by
  obtain ⟨_, _, hpos, _, _, _, _, _, _, _, htop, hlen⟩ := origin_spec
  refine ⟨sdenote prefix80, sterms 0 (sx prefix80), reading_zero, ?_, fun c hc ↦ ?_, ?_⟩
  · rw [length_sterms]
    exact hlen
  · rw [sL_spec _ hpos]
    have := sterms_bound _ _ c hc
    omega
  · rw [signedSum_sterms_zero, sx_spec _ hpos]

end BusyBeaver.BB6.W28

end
