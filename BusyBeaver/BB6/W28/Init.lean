module

public import BusyBeaver.BB6.W28.Defs
import BusyBeaver.BB6.W28.Prefix

@[expose] public section

namespace BusyBeaver.BB6.W28

abbrev Term : Type := Bool × ℤ

def termVal (t : Term) : ℤ := if t.1 then pow2 t.2 else -pow2 t.2

def termsSum (l : List Term) : ℤ := l.foldr (fun t a ↦ termVal t + a) 0

def termsOk (l : List Term) : Prop := ∀ t ∈ l, 0 ≤ t.2

def omegaLe (x : ℤ) (n : ℕ) : Prop := ∃ l, l.length ≤ n ∧ termsOk l ∧ termsSum l = x

def L0 : ℤ := 15546348936670800582926032451279

def K0 : ℤ := 23319523405006200874389048676890

def ones0 : ℤ := 8742546176177142889167185949213

private theorem termsSum_eq_signedSum (l : List Term) : termsSum l = signedSum l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change termVal t + termsSum l = termVal t + signedSum l
    rw [ih]

theorem initReading0 :
    ∃ w, reading 0 = some w ∧ w.aux = false ∧ w.h = .S ∧ stL w = L0 ∧ stK w = K0 := by
  obtain ⟨z, hz, haux, hh, hL, hK, _⟩ := prefix_origin
  exact ⟨z, hz, haux, hh, hL, hK⟩

theorem initX0Range (w : ReadingStart) :
    reading 0 = some w → pow2 (L0 - 4) ≤ stX w ∧ stX w < pow2 L0 := by
  intro hw
  obtain ⟨z, hz, _, _, hL, _⟩ := prefix_origin
  obtain ⟨y, hy, _, _, _, hb⟩ := prefix_origin_bounds
  obtain rfl : w = z := Option.some.inj (hw.symm.trans hz)
  obtain rfl : w = y := Option.some.inj (hw.symm.trans hy)
  rw [hL] at hb
  exact hb

theorem initX0Ones (w : ReadingStart) :
    reading 0 = some w → piT (9999 * L0 / 10000) (stX w) = ones0 := by
  intro hw
  obtain ⟨z, hz, _, _, hL, _, hpi⟩ := prefix_origin
  obtain rfl : w = z := Option.some.inj (hw.symm.trans hz)
  rw [hL] at hpi
  exact hpi

theorem initX0Terms (w : ReadingStart) :
    reading 0 = some w →
      ∃ l : List Term, l.length ≤ 1000 ∧ (∀ t ∈ l, 0 ≤ t.2 ∧ t.2 ≤ L0) ∧ termsSum l = stX w := by
  intro hw
  obtain ⟨z, hz, _, _, hL, _⟩ := prefix_origin
  obtain ⟨y, l, hy, hlen, hpos, hx⟩ := prefix_origin_terms
  obtain rfl : w = z := Option.some.inj (hw.symm.trans hz)
  obtain rfl : w = y := Option.some.inj (hw.symm.trans hy)
  rw [hL] at hpos
  exact ⟨l, hlen, hpos, (termsSum_eq_signedSum l).trans hx.symm⟩

theorem initReadings (i : ℕ) :
    i < 100 →
      ∃ w w' r, reading i = some w ∧ reading (i + 1) = some w' ∧ stR w = some r ∧ r < 1000 := by
  intro hi
  obtain ⟨w, r, _, hw, hr, hr', _⟩ := prefix_window i hi.le
  obtain ⟨w', _, _, hw', _⟩ := prefix_window (i + 1) hi
  exact ⟨w, w', r, hw, hw', hr, hr'⟩

theorem initPositions (i : ℕ) : i ≤ 100 → ∃ c, posC i = some c ∧ |c| < 1000 := by
  intro hi
  obtain ⟨_, _, c, _, _, _, hc, hc'⟩ := prefix_window i hi
  exact ⟨c, hc, hc'⟩

theorem initC100 : posC 100 = some 104 := by
  obtain ⟨_, _, _, _, _, hc, _⟩ := prefix_reading_100
  exact hc

theorem initReading100 : ∃ w, reading 100 = some w ∧ w.aux = false ∧ w.h = .blank := by
  obtain ⟨z, _, hz, haux, hh, _⟩ := prefix_reading_100
  exact ⟨z, hz, haux, hh⟩

theorem initOmega (i : ℕ) (w : ReadingStart) :
    i ≤ 100 → reading i = some w → omegaLe (stX w) 1000 := by
  intro hi hw
  obtain ⟨z, _, lx, hz, _, _, _, hlen, hpos, hx⟩ := prefix_terms i hi
  obtain rfl : w = z := Option.some.inj (hw.symm.trans hz)
  exact ⟨lx, hlen, hpos, (termsSum_eq_signedSum lx).trans hx.symm⟩

theorem initOmega100 (w : ReadingStart) : reading 100 = some w → omegaLe (stX w) 689 := by
  intro hw
  obtain ⟨z, l, hz, _, _, _, hlen, hpos, hx⟩ := prefix_reading_100
  obtain rfl : w = z := Option.some.inj (hw.symm.trans hz)
  exact ⟨l, hlen.le, hpos, (termsSum_eq_signedSum l).trans hx.symm⟩

end BusyBeaver.BB6.W28
