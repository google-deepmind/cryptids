module

public import BusyBeaver.BB6.W28.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace BusyBeaver.BB6.W28

abbrev Sparse : Type := List (ℕ × Bool)

def sg (s : Bool) : ℤ := if s then 1 else -1

def bz (b : Bool) : ℤ := if b then 1 else 0

def sval : Sparse → ℤ
  | [] => 0
  | (g, s) :: t => 2 ^ g * (sg s + 2 * sval t)

theorem pow2_natCast (n : ℕ) : pow2 n = 2 ^ n := by
  simp [pow2]

theorem pow2_of_nonneg {n : ℤ} (h : 0 ≤ n) : pow2 n = 2 ^ n.toNat := ite_eq_left h

theorem pow2_of_neg {n : ℤ} (h : n < 0) : pow2 n = 0 := ite_eq_right (by omega)

theorem pow2_nonneg (n : ℤ) : 0 ≤ pow2 n := by
  unfold pow2
  split <;> positivity

theorem pow2_pos {n : ℤ} (h : 0 ≤ n) : 0 < pow2 n := by
  rw [pow2_of_nonneg h]
  positivity

theorem pow2_add {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : pow2 (a + b) = pow2 a * pow2 b := by
  rw [pow2_of_nonneg ha, pow2_of_nonneg hb, pow2_of_nonneg (add_nonneg ha hb),
    Int.toNat_add ha hb, pow_add]

theorem pow2_mono {a b : ℤ} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [pow2_of_neg ha]
    exact pow2_nonneg b
  · rw [pow2_of_nonneg ha, pow2_of_nonneg (ha.trans h)]
    exact pow_le_pow_right₀ (by norm_num) (Int.toNat_le_toNat h)

theorem pow2_one : pow2 1 = 2 := rfl

theorem pow2_two : pow2 2 = 4 := rfl

theorem pow2_succ {a : ℤ} (ha : 0 ≤ a) : pow2 (a + 1) = 2 * pow2 a := by
  rw [pow2_add ha zero_le_one, pow2_one, mul_comm]

theorem int_ediv_eq {a d q r : ℤ} (h : r + d * q = a) (h₀ : 0 ≤ r) (h₁ : r < d) :
    a / d = q :=
  ((Int.ediv_emod_unique (lt_of_le_of_lt h₀ h₁)).2 ⟨h, h₀, h₁⟩).1

theorem int_emod_eq {a d q r : ℤ} (h : r + d * q = a) (h₀ : 0 ≤ r) (h₁ : r < d) :
    a % d = r :=
  ((Int.ediv_emod_unique (lt_of_le_of_lt h₀ h₁)).2 ⟨h, h₀, h₁⟩).2

def shl1 (k : ℕ) : Sparse → Sparse
  | [] => []
  | (g, s) :: t => (k + g, s) :: t

theorem sval_shl1 (k : ℕ) (l : Sparse) : sval (shl1 k l) = 2 ^ k * sval l := by
  cases l with
  | nil => simp [shl1, sval]
  | cons p t =>
    simp only [shl1, sval, pow_add]
    ring

def bump (s : Bool) : Sparse → Sparse
  | [] => [(0, s)]
  | (0, t) :: r => if s = t then shl1 1 (bump s r) else shl1 1 r
  | (g + 1, t) :: r => (0, s) :: (g, t) :: r

theorem sval_bump (s : Bool) (l : Sparse) : sval (bump s l) = sg s + sval l := by
  induction l with
  | nil => simp [bump, sval]
  | cons p r ih =>
    obtain ⟨g, t⟩ := p
    cases g with
    | zero =>
      cases s <;> cases t <;> simp [bump, sval, sval_shl1, ih, sg] <;> ring
    | succ g =>
      simp only [bump, sval, pow_succ]
      ring

def mergeStep (s : Bool) (t : Sparse) (f : Sparse → Sparse) (b : Sparse) : ℕ → Sparse :=
  List.rec (motive := fun _ ↦ ℕ → Sparse) (fun g ↦ (g, s) :: t)
    (fun p r ih g ↦
      Prod.casesOn p fun h u ↦
        bif Nat.blt g h then (g, s) :: f ((h - g - 1, u) :: r)
        else bif Nat.blt h g then (h, u) :: ih (g - h - 1)
        else bif s == u then shl1 g (shl1 1 (bump s (f r)))
        else shl1 g (shl1 1 (f r)))
    b

theorem mergeStep_cons (s : Bool) (t : Sparse) (f : Sparse → Sparse) (h : ℕ) (u : Bool)
    (r : Sparse) (g : ℕ) :
    mergeStep s t f ((h, u) :: r) g =
      bif Nat.blt g h then (g, s) :: f ((h - g - 1, u) :: r)
      else bif Nat.blt h g then (h, u) :: mergeStep s t f r (g - h - 1)
      else bif s == u then shl1 g (shl1 1 (bump s (f r)))
      else shl1 g (shl1 1 (f r)) := rfl

def sadd (a : Sparse) : Sparse → Sparse :=
  List.rec (motive := fun _ ↦ Sparse → Sparse) (fun b ↦ b)
    (fun p t ih b ↦ Prod.casesOn p fun g s ↦ mergeStep s t ih b g) a

theorem sval_mergeStep (s : Bool) (t : Sparse) (f : Sparse → Sparse)
    (hf : ∀ b, sval (f b) = sval t + sval b) (b : Sparse) (g : ℕ) :
    sval (mergeStep s t f b g) = sval ((g, s) :: t) + sval b := by
  induction b generalizing g with
  | nil =>
    change sval ((g, s) :: t) = sval ((g, s) :: t) + 0
    rw [add_zero]
  | cons p r ih =>
    obtain ⟨h, u⟩ := p
    rw [mergeStep_cons]
    rcases lt_trichotomy g h with h₁ | h₁ | h₁
    · rw [show Nat.blt g h = true by rw [Nat.blt_eq]; omega, Bool.cond_true]
      obtain ⟨d, rfl⟩ : ∃ d, h = g + 1 + d := ⟨h - g - 1, by omega⟩
      rw [show g + 1 + d - g - 1 = d by omega]
      simp only [sval, hf, pow_add]
      ring
    · subst h₁
      rw [show Nat.blt g g = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega,
        Bool.cond_false, Bool.cond_false]
      by_cases hsu : s = u
      · subst hsu
        rw [beq_self_eq_true, Bool.cond_true]
        simp only [sval_shl1, sval_bump, sval, hf]
        ring
      · have hu : sg u = -sg s := by
          cases s <;> cases u <;> first | rfl | exact absurd rfl hsu
        rw [beq_false_of_ne hsu, Bool.cond_false]
        simp only [sval_shl1, sval, hf, hu]
        ring
    · rw [show Nat.blt g h = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega,
        Bool.cond_false, show Nat.blt h g = true by rw [Nat.blt_eq]; omega, Bool.cond_true]
      obtain ⟨d, rfl⟩ : ∃ d, g = h + 1 + d := ⟨g - h - 1, by omega⟩
      rw [show h + 1 + d - h - 1 = d by omega]
      simp only [sval, ih, pow_add]
      ring

theorem sval_sadd (a b : Sparse) : sval (sadd a b) = sval a + sval b := by
  induction a generalizing b with
  | nil =>
    change sval b = 0 + sval b
    rw [zero_add]
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    exact sval_mergeStep s t (sadd t) ih b g

def sneg (l : Sparse) : Sparse :=
  List.rec (motive := fun _ ↦ Sparse) [] (fun p _ ih ↦ Prod.casesOn p fun g s ↦ (g, !s) :: ih) l

theorem sval_sneg (l : Sparse) : sval (sneg l) = -sval l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    have h : sg (!s) = -sg s := by cases s <;> rfl
    change 2 ^ g * (sg (!s) + 2 * sval (sneg t)) = -(2 ^ g * (sg s + 2 * sval t))
    rw [ih, h]
    ring

def ssub (a b : Sparse) : Sparse := sadd a (sneg b)

theorem sval_ssub (a b : Sparse) : sval (ssub a b) = sval a - sval b := by
  rw [ssub, sval_sadd, sval_sneg, sub_eq_add_neg]

def scan (l : Sparse) : ℕ → Bool → Bool × ℕ :=
  List.rec (motive := fun _ ↦ ℕ → Bool → Bool × ℕ) (fun n s ↦ (s, n))
    (fun p _ ih n _ ↦ Prod.casesOn p fun g s ↦ ih (n + g + 1) s) l

def width : Sparse → ℕ
  | [] => 0
  | (g, _) :: t => g + 1 + width t

theorem scan_snd (l : Sparse) (n : ℕ) (s : Bool) : (scan l n s).2 = n + width l := by
  induction l generalizing n s with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨g, u⟩ := p
    change (scan t (n + g + 1) u).2 = n + (g + 1 + width t)
    rw [ih]
    omega

theorem abs_sval_lt (l : Sparse) : -2 ^ width l < sval l ∧ sval l < 2 ^ width l := by
  induction l with
  | nil => simp [sval, width]
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    have hg : (0 : ℤ) < 2 ^ g := by positivity
    have hs : -1 ≤ sg s ∧ sg s ≤ 1 := by cases s <;> decide
    have e : (2 : ℤ) ^ width ((g, s) :: t) = 2 ^ g * (2 * 2 ^ width t) := by
      rw [width, pow_add, pow_succ]
      ring
    have h₁ : 2 ^ g * (sg s + 2 * sval t) < 2 ^ g * (2 * 2 ^ width t) :=
      mul_lt_mul_of_pos_left (by omega) hg
    have h₂ : 2 ^ g * (-(2 * 2 ^ width t)) < 2 ^ g * (sg s + 2 * sval t) :=
      mul_lt_mul_of_pos_left (by omega) hg
    rw [mul_neg] at h₂
    rw [e, sval]
    exact ⟨h₂, h₁⟩

theorem scan_fst (p : ℕ × Bool) (r : Sparse) (n : ℕ) (b : Bool) :
    (scan (p :: r) n b).1 = true ∧ 0 < sval (p :: r) ∨
      (scan (p :: r) n b).1 = false ∧ sval (p :: r) < 0 := by
  induction r generalizing p n b with
  | nil =>
    obtain ⟨g, s⟩ := p
    have h : (0 : ℤ) < 2 ^ g := by positivity
    cases s
    · exact .inr ⟨rfl, by simp [sval, sg]⟩
    · exact .inl ⟨rfl, by simp [sval, sg]⟩
  | cons q r ih =>
    obtain ⟨g, s⟩ := p
    have h : (0 : ℤ) < 2 ^ g := by positivity
    have hs : -1 ≤ sg s ∧ sg s ≤ 1 := by cases s <;> decide
    have e : sval ((g, s) :: q :: r) = 2 ^ g * (sg s + 2 * sval (q :: r)) := rfl
    have e' : scan ((g, s) :: q :: r) n b = scan (q :: r) (n + g + 1) s := rfl
    rw [e, e']
    rcases ih q (n + g + 1) s with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨h₁, mul_pos h (by omega)⟩
    · exact .inr ⟨h₁, mul_neg_of_pos_of_neg h (by omega)⟩

def spos (a : Sparse) : Bool := (scan a 0 false).1

theorem spos_iff (a : Sparse) : spos a = true ↔ 0 < sval a := by
  cases a with
  | nil => simp [spos, scan, sval]
  | cons p r =>
    rcases scan_fst p r 0 false with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp [spos, h₁, h₂]
    · simp [spos, h₁, h₂.le]

def sleb (a b : Sparse) : Bool := !spos (ssub a b)

theorem sleb_iff (a b : Sparse) : sleb a b = true ↔ sval a ≤ sval b := by
  rw [sleb, Bool.not_eq_true', ← Bool.not_eq_true, spos_iff, sval_ssub]
  omega

def sltb (a b : Sparse) : Bool := spos (ssub b a)

theorem sltb_iff (a b : Sparse) : sltb a b = true ↔ sval a < sval b := by
  rw [sltb, spos_iff, sval_ssub]
  omega

def topOk (a : Sparse) (e : ℤ) : Bool :=
  match scan a 0 false with
  | (s, n) => s && decide ((n : ℤ) ≤ e)

theorem topOk_sound (a : Sparse) (e : ℤ) (h : topOk a e = true) :
    0 < sval a ∧ sval a < pow2 e := by
  change (spos a && decide (((scan a 0 false).2 : ℤ) ≤ e)) = true at h
  rw [Bool.and_eq_true, spos_iff, decide_eq_true_eq, scan_snd, Nat.zero_add] at h
  refine ⟨h.1, (abs_sval_lt a).2.trans_le ?_⟩
  rw [← pow2_natCast]
  exact pow2_mono h.2

def sofNatAux : ℕ → ℕ → Sparse
  | 0, _ => []
  | f + 1, n =>
    if n = 0 then []
    else if n % 2 = 0 then shl1 1 (sofNatAux f (n / 2))
    else bump true (shl1 1 (sofNatAux f (n / 2)))

theorem sval_sofNatAux (f n : ℕ) (h : n ≤ f) : sval (sofNatAux f n) = n := by
  induction f generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ f ih =>
    rw [sofNatAux]
    split_ifs with h₀ h₂
    · simp [sval, h₀]
    · rw [sval_shl1, ih _ (by omega), pow_one]
      omega
    · rw [sval_bump, sval_shl1, ih _ (by omega), pow_one, show sg true = 1 from rfl]
      omega

def sofInt : ℤ → Sparse
  | .ofNat n => sofNatAux n n
  | .negSucc n => sneg (sofNatAux (n + 1) (n + 1))

theorem sval_sofInt (z : ℤ) : sval (sofInt z) = z := by
  cases z with
  | ofNat n => exact sval_sofNatAux n n le_rfl
  | negSucc n =>
    rw [sofInt, sval_sneg, sval_sofNatAux _ _ le_rfl]
    rfl

def spw (e : ℤ) : Sparse := if 0 ≤ e then [(e.toNat, true)] else []

theorem sval_spw (e : ℤ) : sval (spw e) = pow2 e := by
  unfold spw pow2
  split <;> simp [sval, sg]

def inPow (a : Sparse) (e : ℤ) : Bool := topOk a e || (spos a && sltb a (spw e))

theorem inPow_iff (a : Sparse) (e : ℤ) : inPow a e = true ↔ 0 < sval a ∧ sval a < pow2 e := by
  rw [inPow, Bool.or_eq_true, Bool.and_eq_true, spos_iff, sltb_iff, sval_spw]
  exact ⟨fun h ↦ h.elim (topOk_sound a e) id, .inr⟩

def lePow (a : Sparse) (e : ℤ) : Bool := topOk a e || (spos a && sleb a (spw e))

theorem lePow_iff (a : Sparse) (e : ℤ) : lePow a e = true ↔ 0 < sval a ∧ sval a ≤ pow2 e := by
  rw [lePow, Bool.or_eq_true, Bool.and_eq_true, spos_iff, sleb_iff, sval_spw]
  refine ⟨fun h ↦ h.elim (fun h ↦ ?_) id, .inr⟩
  exact ⟨(topOk_sound a e h).1, (topOk_sound a e h).2.le⟩

def sshl (k : ℤ) (l : Sparse) : Sparse := if 0 ≤ k then shl1 k.toNat l else []

theorem sval_sshl (k : ℤ) (l : Sparse) : sval (sshl k l) = sval l * pow2 k := by
  unfold sshl pow2
  split
  · rw [sval_shl1, mul_comm]
  · simp [sval]

def shrAux : Bool → ℕ → Sparse → Sparse
  | b, _, [] => if b then [(0, false)] else []
  | b, k, (g, s) :: t =>
    if k ≤ g then
      if b then bump false ((g - k, s) :: t) else (g - k, s) :: t
    else shrAux (!s) (k - g - 1) t

theorem sval_shrAux (l : Sparse) (b : Bool) (k : ℕ) :
    sval (shrAux b k l) = (2 * sval l - bz b) / 2 ^ (k + 1) := by
  induction l generalizing b k with
  | nil =>
    have h : (0 : ℤ) < 2 ^ (k + 1) := by positivity
    cases b
    · simp [shrAux, sval, bz]
    · symm
      refine int_ediv_eq (r := 2 ^ (k + 1) - 1) ?_ (by omega) (by omega)
      simp only [shrAux, sval, sg, bz, Bool.false_eq_true, ↓reduceIte]
      ring
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    rw [shrAux]
    split_ifs with h hb
    · obtain ⟨d, rfl⟩ : ∃ d, g = k + d := ⟨g - k, by omega⟩
      rw [show k + d - k = d by omega, sval_bump]
      have hp : (0 : ℤ) < 2 ^ k := by positivity
      symm
      refine int_ediv_eq (r := 2 ^ (k + 1) - 1) ?_ ?_ (by omega)
      · simp only [sval, sg, bz, hb, pow_add, Bool.false_eq_true, ↓reduceIte]
        ring
      · rw [pow_succ]
        omega
    · obtain ⟨d, rfl⟩ : ∃ d, g = k + d := ⟨g - k, by omega⟩
      rw [show k + d - k = d by omega]
      have hp : (0 : ℤ) < 2 ^ (k + 1) := by positivity
      symm
      refine int_ediv_eq (r := 0) ?_ le_rfl hp
      cases b
      · simp only [sval, bz, pow_add, Bool.false_eq_true, ↓reduceIte]
        ring
      · exact absurd rfl hb
    · obtain ⟨j, rfl⟩ : ∃ j, k = g + 1 + j := ⟨k - g - 1, by omega⟩
      rw [show g + 1 + j - g - 1 = j by omega, ih]
      have hp : (0 : ℤ) < 2 ^ (g + 1) := by positivity
      have inner : (2 * sval ((g, s) :: t) - bz b) / 2 ^ (g + 1)
          = sg s + 2 * sval t - bz b := by
        refine int_ediv_eq (r := if b then 2 ^ (g + 1) - 1 else 0) ?_ ?_ ?_
        · cases b <;> simp only [sval, bz, pow_succ, Bool.false_eq_true, ↓reduceIte] <;> ring
        · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have half : (sg s + 2 * sval t - bz b) / 2 = (2 * sval t - bz (!s)) / 2 := by
        cases s <;> cases b <;> simp only [sg, bz, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [show g + 1 + j + 1 = (g + 1) + (j + 1) by omega, pow_add 2 (g + 1) (j + 1),
        ← Int.ediv_ediv_of_nonneg hp.le, inner, pow_succ', ← Int.ediv_ediv_of_nonneg (by norm_num),
        ← Int.ediv_ediv_of_nonneg (by norm_num), half]

def sshr (k : ℤ) (l : Sparse) : Sparse := if 0 ≤ k then shrAux false k.toNat l else []

theorem sval_shrAux_false (k : ℕ) (l : Sparse) : sval (shrAux false k l) = sval l / 2 ^ k := by
  rw [sval_shrAux, show bz false = 0 from rfl, sub_zero, pow_succ',
    Int.mul_ediv_mul_of_pos _ _ (by norm_num)]

theorem sval_sshr (k : ℤ) (l : Sparse) : sval (sshr k l) = sval l / pow2 k := by
  unfold sshr pow2
  split
  · exact sval_shrAux_false _ _
  · simp [sval]

def naf : ℕ → Sparse → Sparse
  | 0, l => l
  | n + 1, (g, s) :: (0, u) :: r =>
    if s = u then (g, !s) :: naf n (shl1 1 (bump s r))
    else (g, !s) :: naf n (shl1 1 r)
  | n + 1, (g, s) :: (h + 1, u) :: r => (g, s) :: naf n ((h + 1, u) :: r)
  | _ + 1, l => l

theorem sval_naf (n : ℕ) (l : Sparse) : sval (naf n l) = sval l := by
  fun_induction naf n l with
  | case1 => rfl
  | case2 n g s r ih =>
    have hn : sg (!s) = -sg s := by cases s <;> rfl
    simp only [sval, ih, sval_shl1, sval_bump, hn]
    ring
  | case3 n g s u r h ih =>
    have hn : sg (!s) = -sg s := by cases s <;> rfl
    have hu : sg u = -sg s := by
      cases s <;> cases u <;> first | rfl | exact absurd rfl h
    simp only [sval, ih, sval_shl1, hn, hu]
    ring
  | case4 n g s h u r ih =>
    change 2 ^ g * (sg s + 2 * sval (naf n ((h + 1, u) :: r)))
      = 2 ^ g * (sg s + 2 * sval ((h + 1, u) :: r))
    rw [ih]
  | case5 => rfl

def snaf (l : Sparse) : Sparse := naf 4000 l

theorem sval_snaf (l : Sparse) : sval (snaf l) = sval l := sval_naf _ _

def seven : Sparse → Bool
  | [] => true
  | (0, _) :: _ => false
  | (_ + 1, _) :: _ => true

theorem seven_iff (l : Sparse) : seven l = true ↔ sval l % 2 = 0 := by
  match l with
  | [] => simp [seven, sval]
  | (0, s) :: t =>
    have h : sg s % 2 = 1 := by cases s <;> rfl
    simp only [seven, sval, pow_zero, one_mul, Bool.false_eq_true, false_iff]
    omega
  | (g + 1, s) :: t =>
    simp only [seven, sval, pow_succ', mul_assoc, true_iff]
    omega

def slow : Sparse → ℤ
  | [] => 0
  | (g, _) :: _ => g

theorem nu2_sval (l : Sparse) (h : 0 < sval l) : nu2 (sval l) = slow l := by
  match l with
  | [] => simp [sval] at h
  | (g, s) :: t =>
    have hp : (0 : ℤ) < 2 ^ g := by positivity
    have ho : 0 < sg s + 2 * sval t := (mul_pos_iff_of_pos_left hp).1 h
    have hodd : (sg s + 2 * sval t) % 2 = 1 := by
      have : sg s % 2 = 1 := by cases s <;> rfl
      omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ho.le
    have hn0 : n ≠ 0 := by omega
    have hnd : ¬2 ∣ n := by omega
    have e : (2 ^ g * (n : ℤ)).toNat = 2 ^ g * n := by
      rw [show (2 ^ g * (n : ℤ)) = ((2 ^ g * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    simp only [sval, slow, nu2, hn, e]
    rw [padicValNat.mul (by positivity) hn0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hnd, Nat.add_zero]

def bits (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem ones_natCast (n : ℕ) : ones n = bits n := by
  simp [ones, bits]

theorem bits_zero : bits 0 = 0 := by
  simp [bits]

theorem bits_add_two_mul (b n : ℕ) (h : b < 2) : bits (b + 2 * n) = b + bits n := by
  by_cases h₀ : b ≠ 0 ∨ n ≠ 0
  · rw [bits, Nat.digits_add 2 one_lt_two b n h h₀, List.sum_cons, bits]
  · obtain ⟨rfl, rfl⟩ : b = 0 ∧ n = 0 := by omega
    simp [bits_zero]

theorem bits_concat (g c a : ℕ) (h : c < 2 ^ g) : bits (c + 2 ^ g * a) = bits c + bits a := by
  induction g generalizing c with
  | zero =>
    obtain rfl : c = 0 := by simpa using h
    simp [bits_zero]
  | succ g ih =>
    rw [pow_succ'] at h ⊢
    have hc : c % 2 < 2 := Nat.mod_lt _ two_pos
    have e : c + 2 * 2 ^ g * a = c % 2 + 2 * (c / 2 + 2 ^ g * a) := by
      rw [mul_assoc]
      omega
    have e' : bits c = c % 2 + bits (c / 2) := by
      conv_lhs => rw [← Nat.mod_add_div c 2]
      exact bits_add_two_mul _ _ hc
    rw [e, bits_add_two_mul _ _ hc, ih (c / 2) (by omega), e', Nat.add_assoc]

theorem bits_full (g : ℕ) : bits (2 ^ g - 1) = g := by
  induction g with
  | zero => exact bits_zero
  | succ g ih =>
    have h : 0 < 2 ^ g := by positivity
    rw [show 2 ^ (g + 1) - 1 = 1 + 2 * (2 ^ g - 1) by rw [pow_succ']; omega,
      bits_add_two_mul _ _ one_lt_two, ih, Nat.add_comm]

theorem int_mod_concat (a b : ℕ) (c X : ℤ) (h₀ : 0 ≤ c) (h₁ : c < 2 ^ a) :
    (c + 2 ^ a * X) % 2 ^ (a + b) = c + 2 ^ a * (X % 2 ^ b) := by
  have ha : (0 : ℤ) < 2 ^ a := by positivity
  have hb : (0 : ℤ) < 2 ^ b := by positivity
  have hm₀ := Int.emod_nonneg X hb.ne'
  have hm₁ := Int.emod_lt_of_pos X hb
  refine int_emod_eq (q := X / 2 ^ b) ?_ (add_nonneg h₀ (mul_nonneg ha.le hm₀)) ?_
  · conv_rhs => rw [← Int.emod_add_mul_ediv X (2 ^ b)]
    rw [pow_add]
    ring
  · have : 2 ^ a * (X % 2 ^ b) ≤ 2 ^ a * (2 ^ b - 1) :=
      mul_le_mul_of_nonneg_left (by omega) ha.le
    rw [pow_add]
    linarith

def spop : Bool → ℕ → Sparse → ℕ
  | b, t, [] => if b then t else 0
  | b, t, (g, s) :: r =>
    if g < t then (if b then g else 1) + spop (!s) (t - g - 1) r
    else if b then t else 0

theorem bits_neg_one (t : ℕ) (Y : ℤ) : ones ((2 ^ t * Y - 1) % 2 ^ t) = t := by
  have h : (0 : ℤ) < 2 ^ t := by positivity
  have e : (2 ^ t * Y - 1) % 2 ^ t = ((2 ^ t - 1 : ℕ) : ℤ) := by
    have c : ((2 ^ t - 1 : ℕ) : ℤ) = 2 ^ t - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      ring
    rw [c]
    exact int_emod_eq (q := Y - 1) (by ring) (by omega) (by omega)
  rw [e, ones_natCast, bits_full]

theorem spop_spec (l : Sparse) (b : Bool) (t : ℕ) :
    (spop b t l : ℤ) = ones ((sval l - bz b) % 2 ^ t) := by
  induction l generalizing b t with
  | nil =>
    cases b
    · simp [spop, sval, bz, ones]
    · simpa [spop, sval, bz] using (bits_neg_one t 0).symm
  | cons p r ih =>
    obtain ⟨g, s⟩ := p
    rw [spop]
    split_ifs with h hb hb
    · obtain ⟨t', rfl⟩ : ∃ t', t = g + 1 + t' := ⟨t - g - 1, by omega⟩
      rw [show g + 1 + t' - g - 1 = t' by omega, Nat.cast_add, ih]
      have hq : (0 : ℤ) < 2 ^ t' := by positivity
      obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le
        (Int.emod_nonneg (sval r - bz (!s)) hq.ne')
      have hg : (0 : ℤ) < 2 ^ g := by positivity
      have e : sval ((g, s) :: r) - bz b
          = (2 ^ g - 1) + 2 ^ (g + 1) * (sval r - bz (!s)) := by
        cases s <;> simp only [sval, sg, bz, hb, pow_succ, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [e, int_mod_concat (g + 1) t' _ _ (by omega) (by rw [pow_succ]; omega), hM]
      have c : ((2 : ℤ) ^ g - 1) + 2 ^ (g + 1) * (M : ℤ)
          = (((2 ^ g - 1) + 2 ^ (g + 1) * M : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        ring
      have hlt : 2 ^ g - 1 < 2 ^ (g + 1) := by
        rw [pow_succ]
        have : 0 < 2 ^ g := by positivity
        omega
      rw [c, ones_natCast, ones_natCast, bits_concat _ _ _ hlt, bits_full, Nat.cast_add]
    · obtain ⟨t', rfl⟩ : ∃ t', t = g + 1 + t' := ⟨t - g - 1, by omega⟩
      rw [show g + 1 + t' - g - 1 = t' by omega, Nat.cast_add, ih]
      have hq : (0 : ℤ) < 2 ^ t' := by positivity
      obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le
        (Int.emod_nonneg (sval r - bz (!s)) hq.ne')
      have hb' : bz b = 0 := by
        cases b
        · rfl
        · exact absurd rfl hb
      have e : sval ((g, s) :: r) - bz b
          = 0 + 2 ^ g * (1 + 2 ^ 1 * (sval r - bz (!s))) := by
        rw [hb']
        cases s <;> simp only [sval, sg, bz, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] <;> ring
      have hg : (0 : ℤ) < 2 ^ g := by positivity
      rw [e, show g + 1 + t' = g + (1 + t') by omega,
        int_mod_concat g (1 + t') _ _ le_rfl hg,
        int_mod_concat 1 t' _ _ (by norm_num) (by norm_num), hM]
      have c : (0 : ℤ) + 2 ^ g * (1 + 2 ^ 1 * (M : ℤ))
          = ((0 + 2 ^ g * (1 + 2 * M) : ℕ) : ℤ) := by
        push_cast
        ring
      rw [c, ones_natCast, ones_natCast, bits_concat _ _ _ (by positivity),
        bits_add_two_mul _ _ one_lt_two, bits_zero, Nat.zero_add]
      exact (Nat.cast_add _ _).symm
    all_goals
      have e : (2 : ℤ) ^ g = 2 ^ t * 2 ^ (g - t) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have e' : sval ((g, s) :: r) = 2 ^ t * (2 ^ (g - t) * (sg s + 2 * sval r)) := by
        rw [sval, e, mul_assoc]
      rw [e']
    · rw [show bz b = 1 by rw [hb]; rfl, bits_neg_one]
    · have hb' : bz b = 0 := by
        cases b
        · rfl
        · exact absurd rfl hb
      rw [hb', sub_zero, Int.mul_emod_right]
      simp [ones]

def spi (t : ℤ) (l : Sparse) : ℤ := if t ≤ 0 then 0 else (spop false t.toNat l : ℤ)

theorem spi_spec (t : ℤ) (l : Sparse) : spi t l = piT t (sval l) := by
  unfold spi piT
  split_ifs with h
  · rfl
  · rw [spop_spec, pow2_of_nonneg (by omega), show bz false = 0 from rfl, sub_zero]

def signedSum (l : List (Bool × ℤ)) : ℤ :=
  (l.map fun c ↦ if c.1 then pow2 c.2 else -pow2 c.2).sum

def sterms : ℤ → Sparse → List (Bool × ℤ)
  | _, [] => []
  | o, (g, s) :: t => (s, o + g) :: sterms (o + g + 1) t

theorem signedSum_sterms (l : Sparse) (o : ℤ) (h : 0 ≤ o) :
    signedSum (sterms o l) = pow2 o * sval l := by
  induction l generalizing o with
  | nil => simp [sterms, signedSum, sval]
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    have hg : (0 : ℤ) ≤ g := Int.natCast_nonneg g
    have h' := ih (o + g + 1) (by omega)
    simp only [signedSum] at h'
    simp only [sterms, signedSum, List.map_cons, List.sum_cons]
    rw [h', pow2_succ (by omega), pow2_add h hg, pow2_natCast]
    cases s <;> simp only [sval, sg, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem signedSum_sterms_zero (l : Sparse) : signedSum (sterms 0 l) = sval l := by
  rw [signedSum_sterms l 0 le_rfl, show pow2 0 = 1 from rfl, one_mul]

theorem length_sterms (l : Sparse) (o : ℤ) : (sterms o l).length = l.length := by
  induction l generalizing o with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    simp only [sterms, List.length_cons, ih]

theorem sterms_nonneg (l : Sparse) (o : ℤ) (h : 0 ≤ o) : ∀ c ∈ sterms o l, 0 ≤ c.2 := by
  induction l generalizing o with
  | nil => simp [sterms]
  | cons p t ih =>
    obtain ⟨g, s⟩ := p
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · change 0 ≤ o + (g : ℤ)
      omega
    · exact ih (o + g + 1) (by omega) c hc

theorem parsePos_four_mul (n : ℕ) (z : ℤ) (h : 0 < n) :
    parsePos (4 * n) z = parsePos n (z + 2) := by
  rw [parsePos, ite_eq_right (by omega), ite_eq_left (by omega), show 4 * n / 4 = n by omega]

theorem parsePos_pow (j n : ℕ) (z : ℤ) (h : 0 < n) :
    parsePos (4 ^ j * n) z = parsePos n (z + 2 * j) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, parsePos_four_mul _ _ (by positivity), ih]
    congr 1
    push_cast
    ring

theorem parsePos_one (m : ℕ) (z : ℤ) :
    parsePos (4 * m + 1) z =
      (parsePos m 0).map fun r ↦ ((z + 2, QDigit.one) :: r.1, r.2) := by
  rw [parsePos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (4 * m + 1) / 4 = m by omega]

theorem parsePos_two (m : ℕ) (z : ℤ) :
    parsePos (4 * m + 2) z = some ([(z + 2, QDigit.two)], (m : ℤ)) := by
  rw [parsePos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega),
    show (4 * m + 2) / 4 = m by omega]

theorem parsePos_three (m : ℕ) (z : ℤ) :
    parsePos (4 * m + 3) z = some ([(z + 2, QDigit.three)], (m : ℤ)) := by
  rw [parsePos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    show (4 * m + 3) / 4 = m by omega]

def sdigit (s : Bool) (t : Sparse) : ℤ :=
  (sg s + 2 * match t with
    | (0, u) :: _ => sg u
    | _ => 0) % 4

theorem sdigit_spec (s : Bool) (t : Sparse) :
    (sg s + 2 * sval t) % 4 = sdigit s t ∧ (sdigit s t = 1 ∨ sdigit s t = 3) := by
  have hs : sg s = 1 ∨ sg s = -1 := by cases s <;> simp [sg]
  match t with
  | [] =>
    simp only [sdigit, sval]
    exact ⟨trivial, by omega⟩
  | (0, u) :: r =>
    have hu : sg u = 1 ∨ sg u = -1 := by cases u <;> simp [sg]
    simp only [sdigit, sval, pow_zero, one_mul]
    exact ⟨by omega, by omega⟩
  | (g + 1, u) :: r =>
    simp only [sdigit, sval, pow_succ', mul_assoc]
    exact ⟨by omega, by omega⟩

def sparseParse : ℕ → Sparse → ℤ → Option (List Segment × Sparse)
  | 0, _, _ => none
  | n + 1, l, z =>
    if spos l then
      match l with
      | [] => none
      | (g, s) :: t =>
        if g % 2 = 1 then
          some ([(z + 2 * ((g / 2 : ℕ) : ℤ) + 2, .two)], shrAux false 2 ((1, s) :: t))
        else if sdigit s t = 1 then
          if spos (shrAux false 2 ((0, s) :: t)) then
            (sparseParse n (shrAux false 2 ((0, s) :: t)) 0).map fun r ↦
              ((z + 2 * ((g / 2 : ℕ) : ℤ) + 2, .one) :: r.1, r.2)
          else none
        else some ([(z + 2 * ((g / 2 : ℕ) : ℤ) + 2, .three)], shrAux false 2 ((0, s) :: t))
    else none

theorem sparseParse_spec (n : ℕ) (l : Sparse) (z : ℤ) (r : List Segment) (u : Sparse)
    (h : sparseParse n l z = some (r, u)) : parsePos (sval l).toNat z = some (r, sval u) := by
  induction n generalizing l z r u with
  | zero => cases h
  | succ n ih =>
    rw [sparseParse.eq_def] at h
    simp only at h
    split_ifs at h with hpos
    rw [spos_iff] at hpos
    cases l with
    | nil => cases h
    | cons q t =>
      obtain ⟨g, s⟩ := q
      dsimp only at h
      have hg : g = 2 * (g / 2) + g % 2 := (Nat.div_add_mod g 2).symm
      have el : sval ((g, s) :: t) = 4 ^ (g / 2) * sval ((g % 2, s) :: t) := by
        conv_lhs => rw [sval, hg, pow_add, pow_mul]
        rw [show ((2 : ℤ) ^ 2) = 4 by norm_num, sval]
        ring
      have hp : (0 : ℤ) < 4 ^ (g / 2) := by positivity
      have hl0 : 0 < sval ((g % 2, s) :: t) := by
        rw [el] at hpos
        exact (mul_pos_iff_of_pos_left hp).1 hpos
      obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hl0.le
      have hN0 : 0 < N := by omega
      have eN : (sval ((g, s) :: t)).toNat = 4 ^ (g / 2) * N := by
        rw [el, hN, show ((4 : ℤ) ^ (g / 2) * (N : ℤ)) = ((4 ^ (g / 2) * N : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast]
      rw [eN, parsePos_pow _ _ _ hN0]
      have em : sval (shrAux false 2 ((g % 2, s) :: t)) = ((N / 4 : ℕ) : ℤ) := by
        rw [sval_shrAux_false, hN]
        omega
      split_ifs at h with hodd hd hm
      · rw [hodd] at hN em
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hR : N % 4 = 2 := by
          have hs : sg s = 1 ∨ sg s = -1 := by cases s <;> simp [sg]
          simp only [sval, pow_one] at hN
          omega
        rw [em]
        conv_lhs => rw [← Nat.div_add_mod N 4, hR]
        rw [parsePos_two]
      all_goals
        have h0 : g % 2 = 0 := by omega
        rw [h0] at hN em
        have hR : (N : ℤ) % 4 = sdigit s t := by
          rw [← (sdigit_spec s t).1, ← hN, sval, pow_zero, one_mul]
      · cases hr : sparseParse n (shrAux false 2 ((0, s) :: t)) 0 with
        | none => simp [hr] at h
        | some v =>
          obtain ⟨r', u'⟩ := v
          rw [hr, Option.map_some] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have hR1 : N % 4 = 1 := by omega
          have hrec := ih _ _ _ _ hr
          rw [em, Int.toNat_natCast] at hrec
          conv_lhs => rw [← Nat.div_add_mod N 4, hR1]
          rw [parsePos_one, hrec, Option.map_some]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hR3 : N % 4 = 3 := by
          have := (sdigit_spec s t).2
          omega
        rw [em]
        conv_lhs => rw [← Nat.div_add_mod N 4, hR3]
        rw [parsePos_three]

def sfits : List Segment → Bool → ℤ → Sparse → Bool
  | [], _, d, v => sleb v (spw d)
  | s :: t, first, d, v =>
    let k := segK s
    let w := if first then sadd (spw (k + 1)) (sofInt (-1))
      else sadd v (sadd (spw (k + 1)) (sofInt (-2)))
    let d' := carryD k d
    let v' := sadd (sshl (carryJ k) (sadd (shl1 1 w) (sofInt (-1)))) (sofInt 1)
    sleb w (spw d) && sltb (sadd v' (sofInt 2)) (spw d') &&
      match s.2 with
      | .one => sfits t false d' (sadd v' (sofInt 1))
      | .two => sfits t false d' v'
      | .three => sfits t false (d' + 1) (sadd (shl1 1 v') (sofInt 2))

theorem sfits_sound (l : List Segment) (first : Bool) (d : ℤ) (v : Sparse)
    (hk : ∀ s ∈ l, 0 ≤ segK s) (h : sfits l first d v = true) :
    readFits first d (sval v) l = true := by
  induction l generalizing first d v with
  | nil =>
    rw [sfits, sleb_iff, sval_spw] at h
    rw [readFits, decide_eq_true_iff]
    exact h
  | cons s t ih =>
    have k₀ : 0 ≤ segK s := hk s List.mem_cons_self
    have hk' : ∀ s' ∈ t, 0 ≤ segK s' := fun s' hs ↦ hk s' (List.mem_cons_of_mem _ hs)
    rw [sfits] at h
    rw [readFits]
    set w := if first = true then sadd (spw (segK s + 1)) (sofInt (-1))
      else sadd v (sadd (spw (segK s + 1)) (sofInt (-2))) with hw
    have W : sval w = addV first (segK s) (sval v) := by
      rw [hw, addV]
      split
      · rw [sval_sadd, sval_spw, sval_sofInt]
        ring
      · rw [sval_sadd, sval_sadd, sval_spw, sval_sofInt, pow2_succ k₀]
        ring
    set v' := sadd (sshl (carryJ (segK s)) (sadd (shl1 1 w) (sofInt (-1)))) (sofInt 1)
      with hv'
    have V : sval v' = carryV (segK s) (addV first (segK s) (sval v)) := by
      rw [hv', sval_sadd, sval_sshl, sval_sadd, sval_shl1, sval_sofInt, sval_sofInt, W,
        carryV, pow_one]
      ring
    rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    rw [sleb_iff, sval_spw, W] at h₁
    rw [sltb_iff, sval_sadd, sval_spw, sval_sofInt, V] at h₂
    refine ⟨⟨decide_eq_true h₁, decide_eq_true h₂⟩, ?_⟩
    cases hs : s.2 <;> simp only [hs] at h₃ ⊢
    · have := ih _ _ _ hk' h₃
      rwa [sval_sadd, sval_sofInt, V] at this
    · have := ih _ _ _ hk' h₃
      rwa [V] at this
    · have := ih _ _ _ hk' h₃
      rwa [sval_sadd, sval_shl1, sval_sofInt, V, pow_one] at this

def bfits : List Segment → Bool → ℤ → ℤ → Bool
  | [], _, d, B => decide (B ≤ d)
  | s :: t, first, d, B =>
    let k := segK s
    let Bw := if first then k + 1 else max B (k + 1) + 1
    let d' := carryD k d
    let Bv := Bw + 1 + carryJ k
    decide (0 ≤ k) && decide (0 ≤ B) && decide (Bw ≤ d) && decide (Bv + 2 ≤ d') &&
      match s.2 with
      | .one => bfits t false d' (Bv + 1)
      | .two => bfits t false d' Bv
      | .three => bfits t false (d' + 1) (Bv + 2)

theorem bfits_sound (l : List Segment) (first : Bool) (d B v : ℤ)
    (h : bfits l first d B = true) (hB : 0 ≤ B) (hv : first = false → v ≤ pow2 B)
    (hnil : l = [] → v ≤ pow2 B) : readFits first d v l = true := by
  induction l generalizing first d B v with
  | nil =>
    rw [bfits, decide_eq_true_iff] at h
    rw [readFits, decide_eq_true_iff]
    exact (hnil rfl).trans (pow2_mono h)
  | cons s t ih =>
    rw [bfits] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [readFits]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨⟨⟨⟨hk, _⟩, hd⟩, hd'⟩, hrec⟩ := h
    set k := segK s with hk_def
    set Bw := if first = true then k + 1 else max B (k + 1) + 1 with hBw_def
    set Bv := Bw + 1 + carryJ k with hBv_def
    have hj : 0 ≤ carryJ k := by
      unfold carryJ
      omega
    have hBw : 0 ≤ Bw := by
      rw [hBw_def]
      split <;> omega
    have hw : addV first k v ≤ pow2 Bw := by
      rw [addV, hBw_def]
      split
      · omega
      · rename_i hf
        have hv' := hv (by simpa using hf)
        have h₁ : pow2 B ≤ pow2 (max B (k + 1)) := pow2_mono (le_max_left _ _)
        have h₂ : pow2 (k + 1) ≤ pow2 (max B (k + 1)) := pow2_mono (le_max_right _ _)
        have h₃ := pow2_succ (a := max B (k + 1)) (by omega)
        have h₄ := pow2_succ hk
        omega
    have hcv : carryV k (addV first k v) ≤ pow2 Bv := by
      have e : pow2 Bv = 2 * pow2 Bw * pow2 (carryJ k) := by
        rw [hBv_def, pow2_add (by omega) hj, pow2_succ hBw]
      have hp := pow2_pos hj
      have hm : (2 * addV first k v - 1) * pow2 (carryJ k)
          ≤ (2 * pow2 Bw - 1) * pow2 (carryJ k) :=
        mul_le_mul_of_nonneg_right (by omega) hp.le
      rw [carryV, e]
      linarith
    have hBv : 1 ≤ Bv := by omega
    have hT : 2 ≤ pow2 Bv := pow2_mono (a := 1) hBv
    have hT' : pow2 (Bv + 2) ≤ pow2 (carryD k d) := pow2_mono hd'
    have h4 : pow2 (Bv + 2) = pow2 Bv * 4 := by
      rw [pow2_add (by omega) (by omega), pow2_two]
    have h1 : pow2 (Bv + 1) = 2 * pow2 Bv := pow2_succ (by omega)
    refine ⟨⟨hw.trans (pow2_mono hd), by omega⟩, ?_⟩
    cases hs : s.2 <;> simp only [hs] at hrec ⊢
    · exact ih _ _ (Bv + 1) _ hrec (by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
    · exact ih _ _ Bv _ hrec (by omega) (fun _ ↦ hcv) (fun _ ↦ hcv)
    · exact ih _ _ (Bv + 2) _ hrec (by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)

def sreadFits (M : ℤ) : List Segment → Bool
  | [] => sfits [] true M []
  | s :: t =>
    if bfits (s :: t) true M 0 then true
    else (s :: t).all (fun x ↦ decide (0 ≤ segK x)) && sfits (s :: t) true M []

theorem sreadFits_sound (M : ℤ) (l : List Segment) (h : sreadFits M l = true) :
    readFits true M 0 l = true := by
  cases l with
  | nil => exact sfits_sound [] true M [] (by simp) h
  | cons s t =>
    rw [sreadFits] at h
    split_ifs at h with hb
    · refine bfits_sound _ _ _ 0 _ hb le_rfl ?_ ?_
      · intro hf
        cases hf
      · intro hf
        cases hf
    · rw [Bool.and_eq_true, List.all_eq_true] at h
      exact sfits_sound _ true M [] (fun x hx ↦ of_decide_eq_true (h.1 x hx)) h.2

def ssum : ℤ → ℤ → List Segment → Sparse → Sparse
  | _, _, [], acc => acc
  | c, len, s :: t, acc =>
    ssum 1 (len - s.1) t
      (sadd (sshl (3 * len / 2) (sadd (spw (segK s + 2)) (sofInt (-c)))) acc)

theorem segLen_cons (s : Segment) (t : List Segment) : segLen (s :: t) = s.1 + segLen t := by
  simp [segLen]

theorem sval_ssum (l : List Segment) (c len : ℤ) (acc : Sparse) (h : len = segLen l) :
    sval (ssum c len l acc) = sval acc + segSum c l := by
  induction l generalizing c len acc with
  | nil => simp [ssum, segSum]
  | cons s t ih =>
    subst h
    rw [ssum, ih _ _ _ (by rw [segLen_cons]; ring), sval_sadd, sval_sshl, sval_sadd,
      sval_spw, sval_sofInt, segSum]
    ring

structure SRead where
  q : ℤ
  u : Sparse
  D : ℤ
  e : Sparse

def rdenote (o : SRead) : ReadResult := ⟨o.q, sval o.u, o.D, sval o.e⟩

def parseFuel : ℕ := 4000

def sread (M : ℤ) (A : Sparse) (p : ℤ) : Option SRead :=
  match sparseParse parseFuel A 0 with
  | some (l, u) =>
    if sreadFits M l && decide (segLen l < p) && inPow u (p - segLen l) then
      some ⟨segLen l, u, readD M l, sadd (sofInt (segEta l)) (ssum 3 (segLen l) l [])⟩
    else none
  | none => none

theorem parse_sparseParse (A : Sparse) (r : List Segment) (u : Sparse)
    (h : sparseParse parseFuel A 0 = some (r, u)) : parse (sval A) = some (r, sval u) :=
  sparseParse_spec _ _ _ _ _ h

structure SStart where
  M : ℤ
  A : Sparse
  h : Mark
  p : ℤ
  aux : Bool
  deriving DecidableEq

def sdenote (z : SStart) : ReadingStart := ⟨z.M, sval z.A, z.h, z.p, z.aux⟩

theorem sread_sound (z : SStart) (o : SRead) (h : sread z.M z.A z.p = some o) :
    read (sdenote z) = some (rdenote o) := by
  unfold sread at h
  unfold read sdenote
  dsimp only
  cases hP : sparseParse parseFuel z.A 0 with
  | none => simp [hP] at h
  | some v =>
    obtain ⟨l, u⟩ := v
    rw [hP] at h
    rw [parse_sparseParse _ _ _ hP]
    dsimp only at h ⊢
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    obtain ⟨h₃, h₄⟩ := (inPow_iff _ _).1 h₃
    rw [ite_eq_left ⟨sreadFits_sound _ _ h₁, h₂, h₃, h₄⟩]
    simp only [rdenote, sval_sadd, sval_sofInt, sval_ssum _ _ _ _ rfl, sval, zero_add, readE]

def sret (d : ℤ) (v : Sparse) (a : ℤ) : Option SStart :=
  let J := retJ a
  let n := retN d a
  let M' := n + retBeta a
  let A' := sshl (J - 1) (sadd (spw (d + 1)) (sadd (sneg (shl1 1 v)) (sofInt 1)))
  let t := sadd (sshl J (sadd (shl1 1 v) (sofInt (-1)))) (sofInt (2 - retBeta a))
  if lePow v d && decide (1 ≤ J) && (topOk t n || sleb t (spw n)) && inPow A' (n - 1) then
    some ⟨M', A', if retBeta a = 1 then .S else .blank, M' - 1, false⟩
  else none

theorem sret_sound (d : ℤ) (v : Sparse) (a : ℤ) (z' : SStart) (h : sret d v a = some z') :
    ret d (sval v) a = some (sdenote z') := by
  unfold sret at h
  simp only at h
  set A' := sshl (retJ a - 1) (sadd (spw (d + 1)) (sadd (sneg (shl1 1 v)) (sofInt 1))) with hA'
  set t := sadd (sshl (retJ a) (sadd (shl1 1 v) (sofInt (-1)))) (sofInt (2 - retBeta a)) with ht
  have EA : sval A' = (retStart d (sval v) a).A := by
    simp only [hA', retStart, sval_sshl, sval_sadd, sval_sneg, sval_shl1, sval_spw, sval_sofInt]
    ring
  have ET : sval t = retT (sval v) a := by
    simp only [ht, retT, sval_sadd, sval_sshl, sval_shl1, sval_sofInt]
    ring
  split_ifs at h with hc hb
  all_goals
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, Bool.or_eq_true, lePow_iff, inPow_iff, sleb_iff, sval_spw,
      decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅, h₆⟩ := hc
    have h₄' : sval t ≤ pow2 (retN d a) :=
      h₄.elim (fun h ↦ (topOk_sound _ _ h).2.le) id
    rw [ET] at h₄'
    rw [EA] at h₅ h₆
    rw [ret, ite_eq_left ⟨h₁, h₂, h₃, h₄', h₅, h₆⟩]
    simp only [sdenote, EA, retStart, hb, ↓reduceIte]

def stop : Sparse → ℤ
  | [] => -1
  | (g, _) :: t => g + 1 + stop t

def slog2 (y : Sparse) : ℤ := if sleb (spw (stop y)) y then stop y else stop y - 1

def snextRaw (z : SStart) (o : SRead) : Option SStart :=
  let q := o.q
  let u := o.u
  let D := o.D
  let e := o.e
  let l := z.p - q
  match z.h with
  | .S =>
    sret D (sadd e (shl1 1 (sadd (sshl l (sofInt 3)) (sneg (sadd u (sofInt 1))))))
      (3 * (l + 1) + 1)
  | .H =>
    if sltb (spw (l - 1)) u then
      sret D (sadd e (shl1 1 (sadd (spw l) (sneg (sadd u (sofInt 1)))))) (3 * l)
    else none
  | .blank =>
    let Y := sadd (spw (D - 1)) (sadd u (sneg (sshr 1 (sadd e (sofInt 1)))))
    let f := slog2 Y
    if spos Y && decide (0 ≤ f) && sleb (spw f) Y && sltb Y (spw (f + 1)) && sltb u (spw f) &&
        (decide (f = D - 2) || decide (f = D - 1)) then
      if seven e then some ⟨D, sadd Y (sadd (sofInt 1) (sneg (spw f))), .S, f, true⟩
      else if f = D - 1 then some ⟨D + 1, sadd Y (sofInt 1), .H, D, true⟩
      else sret (D + 1) (shl1 1 (sadd (spw D) (sneg (sadd Y (sofInt 1))))) (3 * (D - 1) + 1)
    else none

theorem snextRaw_sound (z : SStart) (o : SRead) (z' : SStart) (h : snextRaw z o = some z') :
    nextRaw (sdenote z) (rdenote o) = some (sdenote z') := by
  unfold snextRaw at h
  unfold nextRaw rdenote
  dsimp only [sdenote]
  change _ = some (sdenote z')
  cases hh : z.h <;> simp only [hh] at h ⊢
  · set Y := sadd (spw (o.D - 1)) (sadd o.u (sneg (sshr 1 (sadd o.e (sofInt 1))))) with hY
    set f := slog2 Y with hf
    have EY : sval Y = blankY o.D (sval o.u) (sval o.e) := by
      simp only [hY, blankY, sval_sadd, sval_sneg, sval_sshr, sval_spw, sval_sofInt, pow2_one]
      ring
    split_ifs at h with hc hev hf1
    all_goals
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, spos_iff, sleb_iff,
        sltb_iff, sval_spw] at hc
      rw [EY] at hc
      obtain ⟨⟨⟨⟨⟨c₁, c₂⟩, c₃⟩, c₄⟩, c₅⟩, c₆⟩ := hc
      have F : ((Nat.log2 (blankY o.D (sval o.u) (sval o.e)).toNat : ℕ) : ℤ) = f := by
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le c₁.le
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le c₂
        rw [hm, pow2_natCast, hn] at c₃
        rw [hm, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
          pow2_natCast, hn] at c₄
        rw [hn, hm, Int.toNat_natCast]
        have hn0 : n ≠ 0 := by omega
        exact congrArg _ ((Nat.log2_eq_iff hn0).2 ⟨by exact_mod_cast c₃, by exact_mod_cast c₄⟩)
      rw [F, ite_eq_left ⟨c₁, c₅, c₆⟩]
      rw [seven_iff] at hev
    · rw [ite_eq_left hev]
      obtain rfl := Option.some.inj h
      simp only [sdenote, sval_sadd, sval_sneg, sval_spw, sval_sofInt, EY]
      rw [show blankY o.D (sval o.u) (sval o.e) + 1 - pow2 f
        = blankY o.D (sval o.u) (sval o.e) + (1 + -pow2 f) by ring]
    · rw [ite_eq_right hev, ite_eq_left hf1]
      obtain rfl := Option.some.inj h
      simp only [sdenote, sval_sadd, sval_sofInt, EY]
    · rw [ite_eq_right hev, ite_eq_right hf1]
      have h' := sret_sound _ _ _ _ h
      simp only [sval_shl1, sval_sadd, sval_sneg, sval_spw, sval_sofInt, EY, pow_one] at h'
      rw [← h']
      congr 1
      ring
  · have h' := sret_sound _ _ _ _ h
    simp only [sval_sadd, sval_shl1, sval_sneg, sval_sshl, sval_sofInt, pow_one] at h'
    rw [← h']
    congr 1
    ring
  · split_ifs at h with hc
    rw [sltb_iff, sval_spw] at hc
    rw [ite_eq_left hc]
    have h' := sret_sound _ _ _ _ h
    simp only [sval_sadd, sval_shl1, sval_sneg, sval_spw, sval_sofInt, pow_one] at h'
    rw [← h']
    congr 1
    ring

def sinRange (z : SStart) : Bool := inPow z.A z.p

theorem sinRange_eq (z : SStart) : sinRange z = startInRange (sdenote z) := by
  unfold sinRange startInRange sdenote
  rw [Bool.eq_iff_iff, inPow_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

def sstartOk (z : SStart) : Bool :=
  sinRange z &&
    decide (z.p = z.M - 2 ∨ z.p = z.M - 1) &&
    if z.aux then decide (z.h ≠ .blank) else decide (z.p = z.M - 1) && decide (z.h ≠ .H)

theorem sstartOk_eq (z : SStart) : sstartOk z = startOk (sdenote z) := by
  rw [sstartOk, startOk, sinRange_eq]
  rfl

def snormal (z : SStart) : SStart := ⟨z.M, snaf z.A, z.h, z.p, z.aux⟩

theorem sdenote_snormal (z : SStart) : sdenote (snormal z) = sdenote z := by
  simp only [sdenote, snormal, sval_snaf]

def snext (z : SStart) : Option SStart :=
  if sstartOk z then
    match sread z.M z.A z.p with
    | some o =>
      match snextRaw z o with
      | some z' => if sinRange (snormal z') then some (snormal z') else none
      | none => none
    | none => none
  else none

theorem snext_sound (z z' : SStart) (h : snext z = some z') :
    next (sdenote z) = some (sdenote z') := by
  unfold snext at h
  unfold next
  rw [← sstartOk_eq]
  split_ifs at h ⊢ with hok
  cases hR : sread z.M z.A z.p with
  | none => simp [hR] at h
  | some o =>
    rw [hR] at h
    dsimp only at h
    rw [sread_sound z o hR, Option.bind_some]
    cases hN : snextRaw z o with
    | none => simp [hN] at h
    | some y =>
      rw [hN] at h
      dsimp only at h
      split_ifs at h with hg
      obtain rfl := Option.some.inj h
      rw [sinRange_eq, sdenote_snormal] at hg
      rw [snextRaw_sound z o y hN, sdenote_snormal, Option.filter_some, ite_eq_left hg]

def sK (z : SStart) : ℤ := 1 + slow z.A

def sL (z : SStart) : ℤ := z.M - sK z

def sx (z : SStart) : Sparse := if z.aux then z.A else sshr (sK z - 1) z.A

def sr (z : SStart) : Option ℤ :=
  match sparseParse parseFuel z.A 0 with
  | some (l, _) => some (if z.aux then segLen l else segLen l - sK z + 1)
  | none => none

theorem sK_spec (z : SStart) (h : 0 < sval z.A) : stK (sdenote z) = sK z := by
  simp only [stK, sK, sdenote, nu2_sval _ h]

theorem sL_spec (z : SStart) (h : 0 < sval z.A) : stL (sdenote z) = sL z := by
  rw [stL, sL, sK_spec z h]
  rfl

theorem sx_spec (z : SStart) (h : 0 < sval z.A) : stX (sdenote z) = sval (sx z) := by
  have e : stX (sdenote z) =
      if z.aux then sval z.A else sval z.A / pow2 (stK (sdenote z) - 1) := rfl
  rw [e, sK_spec z h, sx]
  split_ifs
  · rfl
  · rw [sval_sshr]

theorem sr_spec (z : SStart) (r : ℤ) (h : sr z = some r) : stR (sdenote z) = some r := by
  unfold sr at h
  cases hP : sparseParse parseFuel z.A 0 with
  | none => simp [hP] at h
  | some v =>
    obtain ⟨l, u⟩ := v
    rw [hP] at h
    have hp := parse_sparseParse _ _ _ hP
    have hA : 0 < sval z.A := by
      by_contra hc
      rw [parse, show (sval z.A).toNat = 0 by omega, parsePos] at hp
      simp at hp
    unfold stR stQ
    rw [sK_spec z hA]
    simp only [sdenote, hp, Option.map_some]
    exact h

end BusyBeaver.BB6.W28

end
