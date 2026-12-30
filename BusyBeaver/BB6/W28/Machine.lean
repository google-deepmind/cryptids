module

public import BusyBeaver.BB6.W28.Defs
public import BusyBeaver.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace BusyBeaver.BB6.W28

open Turing BusyBeaver

def leftNat (n : ℕ) : ListBlank (Fin 2) :=
  if n = 0 then default
  else if n % 2 = 0 then (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (leftNat (n / 2)).tail
  else if n = 1 then (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default
  else (0 : Fin 2) >> (1 : Fin 2) >> leftNat (n / 2)
decreasing_by all_goals omega

def gamma : ℕ → ℤ → List (Fin 2)
  | 0, _ => []
  | n + 1, y => 0 :: 0 :: (if y % 2 = 1 then 1 else 0) :: gamma n (y / 2)

def markWord : Mark → List (Fin 2)
  | .blank => []
  | .S => [0, 1]
  | .H => [1]

def config (z : ReadingStart) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> leftNat (pow2 z.M).toNat) {{4}}>
    (gamma z.p.toNat (z.A - 1) +> (markWord z.h +> default))

private abbrev O : Fin 2 := 0

private abbrev I : Fin 2 := 1

private abbrev rep (a : Fin 2) (n : ℕ) (l : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  List.replicate n a +> l

private abbrev ecfg (n : ℤ) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (I >> leftNat n.toNat) {{4}}> r

private abbrev bcfg (n : ℤ) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  leftNat n.toNat {{1}}> r

private theorem rep_zero (a : Fin 2) (l : ListBlank (Fin 2)) : rep a 0 l = l := rfl

private theorem rep_succ (a : Fin 2) (n : ℕ) (l : ListBlank (Fin 2)) :
    rep a (n + 1) l = a >> rep a n l := rfl

private theorem rep_add (a : Fin 2) (m n : ℕ) (l : ListBlank (Fin 2)) :
    rep a (m + n) l = rep a m (rep a n l) := by
  rw [rep, List.replicate_add, ListBlank.append_assoc]

private theorem rep_cons (a : Fin 2) (n : ℕ) (l : ListBlank (Fin 2)) :
    rep a n (a >> l) = rep a (n + 1) l := by
  rw [rep_add a n 1]
  rfl

private theorem zero_blank : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
  apply ListBlank.ext
  intro i
  cases i <;> rfl

private theorem rep_blank (n : ℕ) : rep 0 n default = default := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, zero_blank]

private theorem step_A0 (l r : ListBlank (Fin 2)) :
    step target (l {{0}}> (O >> r)) = some ((I >> l) {{1}}> r) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_A1 (l r : ListBlank (Fin 2)) :
    step target (l {{0}}> (I >> r)) = some ((I >> l) {{5}}> r) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_B0 (l r : ListBlank (Fin 2)) :
    step target (l {{1}}> (O >> r)) = some (l <{{2}} (I >> r)) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_B1 (l r : ListBlank (Fin 2)) :
    step target (l {{1}}> (I >> r)) = some ((I >> l) {{4}}> r) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_C0 (l r : ListBlank (Fin 2)) :
    step target ((O >> l) <{{2}} r) = some (l <{{3}} (O >> r)) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_C1 (l r : ListBlank (Fin 2)) :
    step target ((I >> l) <{{2}} r) = some (l <{{2}} (O >> r)) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_D0 (l r : ListBlank (Fin 2)) :
    step target (l {{3}}> (O >> r)) = some ((I >> l) {{3}}> r) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_D1 (l r : ListBlank (Fin 2)) :
    step target (l {{3}}> (I >> r)) = some ((O >> l) {{1}}> r) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_D0' (l r : ListBlank (Fin 2)) :
    step target ((O >> l) <{{3}} r) = some ((I >> l) {{3}}> r) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_D1' (l r : ListBlank (Fin 2)) :
    step target ((I >> l) <{{3}} r) = some ((O >> l) {{1}}> r) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_E1 (l r : ListBlank (Fin 2)) :
    step target (l {{4}}> (I >> r)) = some ((O >> l) {{1}}> r) := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons]
  rfl

private theorem step_EF0 (q : Fin 6) (hq : q = 4 ∨ q = 5) (l r : ListBlank (Fin 2)) :
    step target (l {{q}}> (O >> r)) = some ((I >> l) {{0}}> r) := by
  rcases hq with rfl | rfl <;>
    · simp only [ListBlank.head_cons, ListBlank.tail_cons]
      rfl

private def nextNum (n : ℕ) : ℕ := if n = 0 then 1 else 2 * n

private theorem leftNat_zero : leftNat 0 = default := by
  rw [leftNat, ite_eq_left rfl]

private theorem leftNat_one : leftNat 1 = O >> I >> I >> default := by
  rw [leftNat, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem leftNat_even (k : ℕ) (hk : 0 < k) :
    leftNat (2 * k) = O >> I >> I >> (leftNat k).tail := by
  rw [leftNat, ite_eq_right (by omega), ite_eq_left (by omega), show 2 * k / 2 = k by omega]

private theorem leftNat_odd (k : ℕ) (hk : 0 < k) :
    leftNat (2 * k + 1) = O >> I >> leftNat k := by
  rw [leftNat, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * k + 1) / 2 = k by omega]

private theorem nat_parity (n : ℕ) (hn : 0 < n) :
    n = 1 ∨ (∃ k, 0 < k ∧ n = 2 * k) ∨ ∃ k, 0 < k ∧ n = 2 * k + 1 := by
  rcases Nat.even_or_odd' n with ⟨k, h | h⟩
  · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr ⟨k, hk, h⟩)

private theorem leftNat_head (n : ℕ) : leftNat n = O >> (leftNat n).tail := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [leftNat_zero, ListBlank.tail_default, zero_blank]
  · rcases nat_parity n hn with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · rw [leftNat_one, ListBlank.tail_cons]
    · rw [leftNat_even k hk, ListBlank.tail_cons]
    · rw [leftNat_odd k hk, ListBlank.tail_cons]

private theorem leftNat_next (n : ℕ) :
    leftNat (nextNum n) = O >> I >> I >> (leftNat n).tail := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [nextNum, ite_eq_left rfl, leftNat_one, leftNat_zero, ListBlank.tail_default]
  · rw [nextNum, ite_eq_right (by omega), leftNat_even n hn]

private theorem nextNum_pos (n : ℕ) : 0 < nextNum n := by
  unfold nextNum
  split_ifs <;> omega

private theorem leftNat_shift (t n : ℕ) (hn : 0 < n) :
    [(0 : Fin 2), 1] ^ t +> leftNat n = leftNat (2 ^ t * (n + 1) - 1) := by
  induction t with
  | zero =>
    rw [list_pow_zero, pow_zero, Nat.one_mul, Nat.add_sub_cancel]
    rfl
  | succ t ih =>
    rw [list_pow_succ, ListBlank.append_assoc, ih]
    have h1 : 0 < 2 ^ t := Nat.two_pow_pos t
    have h2 : 2 ≤ 2 ^ t * (n + 1) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (n + 1) h1)
    have h3 : 2 ^ (t + 1) * (n + 1) - 1 = 2 * (2 ^ t * (n + 1) - 1) + 1 := by
      rw [pow_succ', Nat.mul_assoc]
      omega
    rw [h3, leftNat_odd _ (by omega)]
    rfl

private theorem leftNat_split (p : ℕ) (hp : 0 < p) :
    ∃ t k : ℕ, p = 2 ^ t * (2 * k + 1) ∧
      leftNat p = O >> rep 1 (2 * t + if k = 0 then 2 else 1) (leftNat k) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases nat_parity p hp with rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · refine ⟨0, 0, rfl, ?_⟩
      rw [leftNat_one, leftNat_zero]
      rfl
    · obtain ⟨t, k, h1, h2⟩ := ih m (by omega) hm
      refine ⟨t + 1, k, ?_, ?_⟩
      · rw [h1, pow_succ']
        ring
      · rw [leftNat_even m hm, h2, ListBlank.tail_cons,
          show 2 * (t + 1) + (if k = 0 then 2 else 1) =
            2 * t + (if k = 0 then 2 else 1) + 1 + 1 by omega]
        rfl
    · refine ⟨0, m, by omega, ?_⟩
      rw [leftNat_odd m hm, ite_eq_right (by omega)]
      rfl

private theorem leftNat_pow (t : ℕ) : leftNat (2 ^ t) = O >> rep 1 (2 * t + 2) default := by
  induction t with
  | zero => exact leftNat_one
  | succ t ih =>
    rw [pow_succ', leftNat_even _ (Nat.two_pow_pos t), ih, ListBlank.tail_cons]
    rfl

private theorem leftNat_nonpow (n d : ℕ) (h1 : 2 ^ d < n) (h2 : n < 2 ^ (d + 1)) :
    ∃ t k : ℕ, 0 < k ∧ n = 2 ^ t * (2 * k + 1) ∧
      leftNat n = O >> rep 1 (2 * t + 1) (leftNat k) := by
  obtain ⟨t, k, hv, hw⟩ := leftNat_split n (by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hv' : n = 2 ^ t := by simpa using hv
    rw [hv', Nat.pow_lt_pow_iff_right (by omega)] at h1 h2
    omega
  · rw [ite_eq_right (by omega)] at hw
    exact ⟨t, k, hk, hv, hw⟩

private theorem B_run (a g : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesPlus target ((O >> rep 1 a (O >> l)) {{1}}> (O >> rep 1 g (O >> r)))
      ((O >> I >> I >> l) {{1}}> rep 1 (a + g) (O >> r)) := by
  induction a generalizing g with
  | zero =>
    rw [Nat.zero_add, rep_zero]
    refine ReachesPlus.head (step_B0 _ _) ?_
    refine ReachesStar.head (step_C0 _ _) ?_
    refine ReachesStar.head (step_D0' _ _) ?_
    refine ReachesStar.head (step_D0 _ _) ?_
    exact ReachesStar.head (step_D1 _ _) (ReachesStar.refl _ _)
  | succ a ih =>
    refine ReachesPlus.head (step_B0 _ _) ?_
    refine ReachesStar.head (step_C0 _ _) ?_
    refine ReachesStar.head (step_D1' _ _) ?_
    rw [show a + 1 + g = a + (g + 1) by omega]
    exact (ih (g + 1)).to_star

private theorem B_ones (t : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesStar target (l {{1}}> rep 1 (2 * t) r) (([(0 : Fin 2), 1] ^ t +> l) {{1}}> r) := by
  induction t generalizing l with
  | zero => exact ReachesStar.refl _ _
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, rep_succ, rep_succ]
    refine ReachesStar.head (step_B1 _ _) ?_
    refine ReachesStar.head (step_E1 _ _) ?_
    have h : [(0 : Fin 2), 1] ^ (t + 1) +> l = [(0 : Fin 2), 1] ^ t +> (O >> I >> l) := by
      rw [list_pow_succ', ListBlank.append_assoc]
      rfl
    rw [h]
    exact ih _

private theorem B_even (t n : ℕ) (r : ListBlank (Fin 2)) :
    ReachesPlus target ((O >> rep 1 (2 * t) (leftNat n)) {{1}}> (O >> O >> r))
      (leftNat (2 ^ t * (nextNum n + 1) - 1) {{1}}> (O >> r)) := by
  have h := B_run (2 * t) 0 (leftNat n).tail r
  rw [← leftNat_head, ← leftNat_next, Nat.add_zero, rep_zero] at h
  refine h.trans_star ?_
  rw [← leftNat_shift _ _ (nextNum_pos n)]
  exact B_ones _ _ _

private theorem B_odd (t n : ℕ) (r : ListBlank (Fin 2)) :
    ReachesPlus target ((O >> rep 1 (2 * t + 1) (leftNat n)) {{1}}> (O >> O >> r))
      ((I >> leftNat (2 ^ t * (nextNum n + 1) - 1)) {{4}}> (O >> r)) := by
  have h := B_run (2 * t + 1) 0 (leftNat n).tail r
  rw [← leftNat_head, ← leftNat_next, Nat.add_zero, rep_zero,
    rep_add 1 (2 * t) 1 (O >> r)] at h
  refine h.trans_star ((B_ones _ _ _).trans ?_)
  rw [leftNat_shift _ _ (nextNum_pos n)]
  exact ReachesStar.head (step_B1 _ _) (ReachesStar.refl _ _)

private theorem toNat_two_pow (m : ℕ) : ((2 : ℤ) ^ m).toNat = 2 ^ m := by
  rw [show (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]

private theorem two_pow_pos' (m : ℕ) : (0 : ℤ) < 2 ^ m := pow_pos (by omega) m

private theorem two_pow_succ (m : ℕ) : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m

private theorem two_le_two_pow (m : ℕ) (hm : 1 ≤ m) : (2 : ℤ) ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have := two_pow_pos' k
  rw [two_pow_succ]
  omega

private theorem nat_nonpow (n : ℤ) (d : ℕ) (h1 : (2 : ℤ) ^ d < n) (h2 : n < 2 ^ (d + 1)) :
    ∃ N : ℕ, n = N ∧ 2 ^ d < N ∧ N < 2 ^ (d + 1) := by
  have := two_pow_pos' d
  refine ⟨n.toNat, by omega, ?_, ?_⟩
  · have h : ((2 ^ d : ℕ) : ℤ) < (n.toNat : ℤ) := by
      push_cast
      omega
    exact_mod_cast h
  · have h : (n.toNat : ℤ) < ((2 ^ (d + 1) : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast h

private theorem peel_nonpow (n : ℤ) (d : ℕ) (r : ListBlank (Fin 2))
    (h1 : (2 : ℤ) ^ d < n) (h2 : n < 2 ^ (d + 1)) :
    ReachesPlus target (bcfg n (O >> O >> r)) (ecfg (n - 1) (O >> r)) := by
  obtain ⟨N, rfl, h1', h2'⟩ := nat_nonpow n d h1 h2
  obtain ⟨t, k, hk, hv, hw⟩ := leftNat_nonpow N d h1' h2'
  have h : ((N : ℤ) - 1).toNat = 2 ^ t * (nextNum k + 1) - 1 := by
    rw [show ((N : ℤ) - 1).toNat = N - 1 by omega, nextNum, ite_eq_right (by omega), ← hv]
  unfold bcfg ecfg
  rw [Int.toNat_natCast, h, hw]
  exact B_odd _ _ _

private theorem peel_pow (t : ℕ) (r : ListBlank (Fin 2)) :
    ReachesPlus target (bcfg (2 ^ t) (O >> O >> r)) (bcfg (2 ^ (t + 2) - 1) (O >> r)) := by
  have h : ((2 : ℤ) ^ (t + 2) - 1).toNat = 2 ^ (t + 1) * (nextNum 0 + 1) - 1 := by
    have e : (2 : ℤ) ^ (t + 2) = ((2 ^ (t + 1) * 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, show nextNum 0 + 1 = 2 from rfl]
    omega
  unfold bcfg
  rw [h, toNat_two_pow, leftNat_pow, ← leftNat_zero,
    show 2 * t + 2 = 2 * (t + 1) by omega]
  exact B_even _ _ _

private theorem B_zero_one (n : ℤ) (d : ℕ) (r : ListBlank (Fin 2))
    (h1 : (2 : ℤ) ^ d < n) (h2 : n < 2 ^ (d + 1)) :
    ReachesPlus target (bcfg n (O >> I >> O >> r)) (bcfg (2 * n - 1) (O >> r)) := by
  obtain ⟨N, rfl, h1', h2'⟩ := nat_nonpow n d h1 h2
  obtain ⟨t, k, hk, hv, hw⟩ := leftNat_nonpow N d h1' h2'
  have h : (2 * (N : ℤ) - 1).toNat = 2 ^ (t + 1) * (nextNum k + 1) - 1 := by
    have e : 2 ^ (t + 1) * (nextNum k + 1) = 2 * N := by
      rw [nextNum, ite_eq_right (by omega), hv, pow_succ']
      ring
    rw [e]
    omega
  unfold bcfg
  rw [Int.toNat_natCast, h, hw, ← leftNat_shift _ _ (nextNum_pos k)]
  have run := B_run (2 * t + 1) 1 (leftNat k).tail r
  rw [← leftNat_head, ← leftNat_next,
    show 2 * t + 1 + 1 = 2 * (t + 1) by omega] at run
  exact run.trans_star (B_ones _ _ _)

private theorem C_start (a : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesStar target ((O >> rep 1 (a + 1) (O >> l)) <{{2}} (O >> r))
      ((O >> rep 1 a (O >> l)) {{1}}> (O >> O >> r)) := by
  refine ReachesStar.head (step_C0 _ _) ?_
  exact ReachesStar.head (step_D1' _ _) (ReachesStar.refl _ _)

private theorem C_nonpow (n : ℤ) (d : ℕ) (r : ListBlank (Fin 2))
    (h1 : (2 : ℤ) ^ d < n) (h2 : n < 2 ^ (d + 1)) :
    ReachesPlus target (leftNat n.toNat <{{2}} (O >> O >> r)) (bcfg (n - 1) (O >> O >> r)) := by
  obtain ⟨N, rfl, h1', h2'⟩ := nat_nonpow n d h1 h2
  obtain ⟨t, k, hk, hv, hw⟩ := leftNat_nonpow N d h1' h2'
  have h : ((N : ℤ) - 1).toNat = 2 ^ t * (nextNum k + 1) - 1 := by
    rw [show ((N : ℤ) - 1).toNat = N - 1 by omega, nextNum, ite_eq_right (by omega), ← hv]
  unfold bcfg
  rw [Int.toNat_natCast, h, hw]
  refine ReachesStar.trans_plus ?_ (B_even t k (O >> r))
  have start := C_start (2 * t) (leftNat k).tail (O >> r)
  rwa [← leftNat_head] at start

private theorem C_pow (t : ℕ) (r : ListBlank (Fin 2)) :
    ReachesPlus target (leftNat (2 ^ t) <{{2}} (O >> O >> r))
      (ecfg (2 ^ (t + 1) - 1) (O >> O >> r)) := by
  have h : ((2 : ℤ) ^ (t + 1) - 1).toNat = 2 ^ t * (nextNum 0 + 1) - 1 := by
    have e : (2 : ℤ) ^ (t + 1) = ((2 ^ t * 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, show nextNum 0 + 1 = 2 from rfl]
    omega
  unfold ecfg
  rw [h, leftNat_pow]
  have start := C_start (2 * t + 1) default (O >> r)
  rw [zero_blank] at start
  refine ReachesStar.trans_plus start ?_
  rw [← leftNat_zero]
  exact B_odd _ _ _

private theorem C_clear (n : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesStar target (rep 1 n l <{{2}} r) (l <{{2}} rep 0 n r) := by
  induction n generalizing r with
  | zero => exact ReachesStar.refl _ _
  | succ n ih =>
    refine ReachesStar.head (step_C1 _ _) ?_
    rw [← rep_cons]
    exact ih _

private def code (b : Bool) : List (Fin 2) := if b then [0, 1] else [0, 0, 1]

private def word (bs : List Bool) : List (Fin 2) := bs.flatMap code

private def onesOf : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 else 3) + onesOf bs

private def marks : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + marks bs

private theorem word_append (a b : List Bool) : word (a ++ b) = word a ++ word b :=
  List.flatMap_append

private theorem ones_marks (bs : List Bool) : onesOf bs + marks bs = 3 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [onesOf, marks] <;> omega

private theorem marks_append (a b : List Bool) : marks (a ++ b) = marks a + marks b := by
  induction a with
  | nil => simp [marks]
  | cons x a ih => rw [List.cons_append, marks, marks, ih, Nat.add_assoc]

private theorem onesOf_append (a b : List Bool) : onesOf (a ++ b) = onesOf a + onesOf b := by
  induction a with
  | nil => simp [onesOf]
  | cons x a ih => rw [List.cons_append, onesOf, onesOf, ih, Nat.add_assoc]

private theorem marks_false (n : ℕ) : marks (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, marks, ih]

private theorem onesOf_false (n : ℕ) : onesOf (List.replicate n false) = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, onesOf, ih]
    omega

private theorem run_word (bs : List Bool) (q : Fin 6) (hq : q = 4 ∨ q = 5)
    (l x : ListBlank (Fin 2)) (c : Cfg (Fin 2) (Fin 6))
    (h : ReachesStar target ((I >> rep 1 (onesOf bs) l) {{0}}> x) c) :
    ReachesPlus target (l {{q}}> (word bs +> (O >> x))) c := by
  induction bs generalizing q l with
  | nil => exact ReachesPlus.head (step_EF0 q hq _ _) h
  | cons b bs ih =>
    cases b
    · refine ReachesPlus.head (step_EF0 q hq _ _) ?_
      refine ReachesStar.head (step_A0 _ _) ?_
      refine ReachesStar.head (step_B1 _ _) ?_
      refine (ih 4 (Or.inl rfl) _ ?_).to_star
      rw [rep_cons, rep_cons, rep_cons,
        show onesOf bs + 1 + 1 + 1 = onesOf (false :: bs) by simp [onesOf]; omega]
      exact h
    · refine ReachesPlus.head (step_EF0 q hq _ _) ?_
      refine ReachesStar.head (step_A1 _ _) ?_
      refine (ih 5 (Or.inr rfl) _ ?_).to_star
      rw [rep_cons, rep_cons,
        show onesOf bs + 1 + 1 = onesOf (true :: bs) by simp [onesOf]; omega]
      exact h

private theorem run_zero (n : ℤ) (bs : List Bool) (r : ListBlank (Fin 2)) :
    ReachesPlus target (ecfg n (word bs +> (O >> O >> O >> r)))
      (leftNat n.toNat <{{2}} rep 0 (onesOf bs + 3) (I >> r)) := by
  refine run_word bs 4 (Or.inl rfl) _ _ _ ?_
  refine ReachesStar.head (step_A0 _ _) ?_
  refine ReachesStar.head (step_B0 _ _) ?_
  rw [rep_cons, ← rep_succ, ← rep_succ]
  exact C_clear _ _ _

private theorem run_H (n : ℤ) (bs : List Bool) (x : ListBlank (Fin 2))
    (h : bs = [] ∨ ∃ bs', bs = bs' ++ [false]) :
    ReachesPlus target (ecfg n (word bs +> (I >> x)))
      ((O >> rep 1 (onesOf bs + 1) (leftNat n.toNat)) {{1}}> x) := by
  rcases h with rfl | ⟨bs', rfl⟩
  · exact ReachesPlus.head (step_E1 _ _) (ReachesStar.refl _ _)
  · have e : word (bs' ++ [false]) +> (I >> x) = word bs' +> (O >> O >> I >> I >> x) := by
      rw [word_append, ListBlank.append_assoc]
      rfl
    rw [e]
    refine run_word bs' 4 (Or.inl rfl) _ _ _ ?_
    refine ReachesStar.head (step_A0 _ _) ?_
    refine ReachesStar.head (step_B1 _ _) ?_
    refine ReachesStar.head (step_E1 _ _) ?_
    rw [onesOf_append, rep_cons, ← rep_succ, ← rep_succ, ← rep_succ]
    exact ReachesStar.refl _ _

private def hcode : ℕ → List (Fin 2)
  | 0 => [0, 0, 1]
  | 1 => [0, 1]
  | _ => [1]

private theorem zeros_hcode (bs : List Bool) (k h : ℕ) (r : ListBlank (Fin 2))
    (e : onesOf bs + k + h = 3 * bs.length + 2) (hh : h ≤ 2) :
    rep 0 (onesOf bs + k) (I >> r) = rep 0 (3 * bs.length) (hcode h +> r) := by
  rw [show onesOf bs + k = 3 * bs.length + (2 - h) by omega, rep_add]
  congr 1
  obtain rfl | rfl | rfl : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  all_goals rfl

private theorem inc_step (d : ℕ) (v : ℤ) (bs : List Bool) (r : ListBlank (Fin 2))
    (hv : 1 ≤ v) (hb : v + 2 ≤ 2 ^ d) (hm : marks bs ≤ 2) :
    ReachesPlus target (ecfg (2 ^ (d + 1) - v) (word bs +> rep 0 3 r))
      (ecfg (2 ^ (d + 1) - (v + 2)) (rep 0 (3 * bs.length) (hcode (marks bs) +> r))) := by
  have P := two_pow_succ d
  have OM := ones_marks bs
  refine (run_zero _ _ _).trans ?_
  rw [← zeros_hcode bs 2 (marks bs) r (by omega) hm]
  refine (C_nonpow _ d (rep 0 (onesOf bs + 1) (I >> r)) (by omega) (by omega)).trans ?_
  rw [show (2 : ℤ) ^ (d + 1) - (v + 2) = 2 ^ (d + 1) - v - 1 - 1 by ring]
  exact peel_nonpow _ d _ (by omega) (by omega)

private theorem inc_first (m : ℕ) (bs : List Bool) (r : ListBlank (Fin 2)) :
    ReachesPlus target (ecfg (2 ^ m) (word bs +> rep 0 3 r))
      (ecfg (2 ^ (m + 1) - 1) (rep 0 (onesOf bs + 3) (I >> r))) := by
  refine (run_zero _ _ _).trans ?_
  rw [toNat_two_pow]
  exact C_pow m (rep 0 (onesOf bs + 1) (I >> r))

private theorem inc_one (d : ℕ) (bs : List Bool) (r : ListBlank (Fin 2))
    (hd : 1 ≤ d) (hm : marks bs ≤ 1) :
    ReachesPlus target (ecfg (2 ^ d + 1) (word bs +> rep 0 3 r))
      (ecfg (2 ^ (d + 1 + 1) - 2) (rep 0 (3 * bs.length) (hcode (marks bs + 1) +> r))) := by
  have P := two_pow_succ d
  have P2 := two_pow_succ (d + 1)
  have P1 := two_le_two_pow d hd
  have OM := ones_marks bs
  refine (run_zero _ _ _).trans ?_
  rw [← zeros_hcode bs 1 (marks bs + 1) r (by omega) (by omega)]
  refine (C_nonpow _ d (rep 0 (onesOf bs + 1) (I >> r)) (by omega) (by omega)).trans ?_
  rw [show (2 : ℤ) ^ d + 1 - 1 = 2 ^ d by ring]
  refine (peel_pow d (rep 0 (onesOf bs + 1) (I >> r))).trans ?_
  rw [show d + 2 = d + 1 + 1 from rfl,
    show (2 : ℤ) ^ (d + 1 + 1) - 2 = 2 ^ (d + 1 + 1) - 1 - 1 by ring]
  exact peel_nonpow _ (d + 1) (rep 0 (onesOf bs) (I >> r)) (by omega) (by omega)

private theorem gamma_succ (n : ℕ) (y : ℤ) :
    gamma (n + 1) y = 0 :: 0 :: (if y % 2 = 1 then 1 else 0) :: gamma n (y / 2) := rfl

private theorem gamma_app (n m : ℕ) (y : ℤ) :
    gamma (n + m) y = gamma n y ++ gamma m (y / 2 ^ n) := by
  induction n generalizing y with
  | zero => simp [gamma]
  | succ n ih =>
    rw [Nat.add_right_comm, gamma_succ, gamma_succ, ih, two_pow_succ,
      Int.ediv_ediv_of_nonneg (by omega : (0 : ℤ) ≤ 2)]
    rfl

private theorem gamma_period (n : ℕ) (y k : ℤ) : gamma n (y + 2 ^ n * k) = gamma n y := by
  induction n generalizing y k with
  | zero => rfl
  | succ n ih =>
    rw [two_pow_succ, Int.mul_assoc, gamma_succ, gamma_succ,
      show (y + 2 * (2 ^ n * k)) % 2 = y % 2 by omega,
      show (y + 2 * (2 ^ n * k)) / 2 = y / 2 + 2 ^ n * k by omega, ih]

private theorem gamma_zero (n : ℕ) : gamma n 0 = List.replicate (3 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gamma_succ, show (0 : ℤ) / 2 = 0 from rfl, ih]
    rfl

private theorem gamma_ones (n : ℕ) : gamma n (2 ^ n - 1) = word (List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have P := two_pow_succ n
    rw [gamma_succ, show ((2 : ℤ) ^ (n + 1) - 1) % 2 = 1 by omega,
      show ((2 : ℤ) ^ (n + 1) - 1) / 2 = 2 ^ n - 1 by omega, ih, ite_eq_left rfl]
    rfl

private theorem gamma_snoc (n : ℕ) (y : ℤ) :
    gamma (n + 1) y = gamma n y ++ [0, 0, if y / 2 ^ n % 2 = 1 then 1 else 0] := by
  rw [gamma_app]
  rfl

private theorem gamma_low (n : ℕ) (y : ℤ) (h0 : 0 ≤ y) (h1 : y < 2 ^ n) :
    gamma (n + 1) y = gamma n y ++ [0, 0, 0] := by
  rw [gamma_snoc, Int.ediv_eq_zero_of_lt h0 h1]
  rfl

private theorem gamma_high (n : ℕ) (y : ℤ) (h0 : 0 ≤ y) (h1 : y < 2 ^ n) :
    gamma (n + 1) (2 ^ n + y) = gamma n y ++ [0, 0, 1] := by
  have P := two_pow_pos' n
  have e : (2 ^ n + y) / 2 ^ n = 1 := by
    rw [show 2 ^ n + y = y + 1 * 2 ^ n by ring, Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt h0 h1]
    rfl
  rw [gamma_snoc, e, show 2 ^ n + y = y + 2 ^ n * 1 by ring, gamma_period]
  rfl

private theorem tail_gamma (n : ℕ) (y : ℤ) (s : ListBlank (Fin 2)) :
    gamma (n + 1) y +> s = O >> ((gamma (n + 1) y).tail +> s) := rfl

private theorem gamma_extend (n m : ℕ) (y : ℤ) (h0 : 0 ≤ y) (h1 : y < 2 ^ n) (hm : n ≤ m) :
    gamma m y +> default = gamma n y +> (default : ListBlank (Fin 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [gamma_app, Int.ediv_eq_zero_of_lt h0 h1, gamma_zero, ListBlank.append_assoc]
  exact congrArg _ (rep_blank _)

private theorem tail_gamma_extend (n m : ℕ) (y : ℤ) (h0 : 0 ≤ y) (h1 : y < 2 ^ n)
    (hn : 1 ≤ n) (hm : n ≤ m) :
    (gamma m y).tail +> default = (gamma n y).tail +> (default : ListBlank (Fin 2)) := by
  have G := gamma_extend n m y h0 h1 hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans hn hm)
  rw [tail_gamma m, tail_gamma n] at G
  simpa using congrArg ListBlank.tail G

private theorem count_up (n d : ℕ) (m v : ℤ) (r : ListBlank (Fin 2))
    (hm0 : 0 ≤ m) (hm : m < 2 ^ n) (hv : 1 ≤ v) (hb : v + 2 * m ≤ 2 ^ d) :
    ReachesStar target (ecfg (2 ^ (d + 1) - v) (rep 0 (3 * n) r))
      (ecfg (2 ^ (d + 1) - (v + 2 * m)) (gamma n m +> r)) := by
  induction n generalizing m v r with
  | zero =>
    obtain rfl : m = 0 := by
      rw [pow_zero] at hm
      omega
    rw [Int.mul_zero, Int.add_zero]
    exact ReachesStar.refl _ _
  | succ n ih =>
    have P := two_pow_succ n
    have Pn := two_pow_pos' n
    rw [show 3 * (n + 1) = 3 * n + 3 by omega, rep_add]
    by_cases C : m < 2 ^ n
    · rw [gamma_low n m hm0 C, ListBlank.append_assoc]
      exact ih m v _ hm0 C hv hb
    · refine (ih (2 ^ n - 1) v _ (by omega) (by omega) hv (by omega)).trans ?_
      rw [gamma_ones]
      have inc := inc_step d (v + 2 * (2 ^ n - 1)) (List.replicate n false) r (by omega)
        (by omega) (by rw [marks_false]; omega)
      rw [marks_false, List.length_replicate] at inc
      refine inc.to_star.trans ?_
      have more := ih (m - 2 ^ n) (v + 2 * (2 ^ n - 1) + 2) (hcode 0 +> r) (by omega) (by omega)
        (by omega) (by omega)
      have e : gamma (n + 1) m = gamma n (m - 2 ^ n) ++ [0, 0, 1] := by
        rw [← gamma_high n (m - 2 ^ n) (by omega) (by omega)]
        congr 1
        omega
      rw [e, ListBlank.append_assoc, show v + 2 * m =
        v + 2 * (2 ^ n - 1) + 2 + 2 * (m - 2 ^ n) by ring]
      exact more

private theorem tail_zeros (n : ℕ) :
    (List.replicate (3 * n) (0 : Fin 2) ++ [0, 0, 1]).tail =
      List.replicate (3 * n) 0 ++ [0, 1] := by
  have e : List.replicate (3 * n) (0 : Fin 2) ++ [0, 0, 1] =
      (List.replicate (3 * n) 0 ++ [0]) ++ [0, 1] := by
    rw [List.append_assoc]
    rfl
  rw [e, ← List.replicate_succ', List.replicate_succ]
  rfl

private theorem fill (n : ℕ) (u : ℤ) (h0 : 0 < u) (h1 : u < 2 ^ n) :
    ∃ bs : List Bool, bs.length = n ∧ marks bs = 1 ∧
      ((2 : ℤ) ^ n < 2 * u → ∃ bs', bs = bs' ++ [false]) ∧
      ∀ (d : ℕ) (v : ℤ) (r : ListBlank (Fin 2)), 1 ≤ v → v + 2 * (2 ^ n - 1 - u) ≤ 2 ^ d →
        ReachesStar target (ecfg (2 ^ (d + 1) - v) ((gamma n u).tail +> r))
          (ecfg (2 ^ (d + 1) - (v + 2 * (2 ^ n - 1 - u))) (word bs +> r)) := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero] at h1
    omega
  | succ n ih =>
    have P := two_pow_succ n
    have Pn := two_pow_pos' n
    have W : word (List.replicate n false ++ [true]) = gamma n (2 ^ n - 1) ++ [0, 1] := by
      rw [word_append, gamma_ones]
      rfl
    have N1 : (List.replicate n false ++ [true]).length = n + 1 := by simp
    have N2 : marks (List.replicate n false ++ [true]) = 1 := by
      rw [marks_append, marks_false]
      rfl
    rcases lt_trichotomy u (2 ^ n) with C | C | C
    · obtain ⟨bs, L1, M1, _, R⟩ := ih u h0 C
      refine ⟨_, N1, N2, fun h => by omega, fun d v r hv hb => ?_⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        refine Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero fun h => ?_)
        rw [h, pow_zero] at C
        omega
      have e : (gamma (n' + 1 + 1) u).tail = (gamma (n' + 1) u).tail ++ [0, 0, 0] := by
        rw [gamma_low (n' + 1) u (by omega) C]
        rfl
      rw [e, ListBlank.append_assoc]
      refine (R d v _ hv (by omega)).trans ?_
      have inc := inc_step d (v + 2 * (2 ^ (n' + 1) - 1 - u)) bs r (by omega) (by omega) (by omega)
      rw [M1, L1] at inc
      refine inc.to_star.trans ?_
      have more := count_up (n' + 1) d (2 ^ (n' + 1) - 1)
        (v + 2 * (2 ^ (n' + 1) - 1 - u) + 2) (hcode 1 +> r) (by omega) (by omega) (by omega)
        (by omega)
      rw [show v + 2 * (2 ^ (n' + 1 + 1) - 1 - u) =
        v + 2 * (2 ^ (n' + 1) - 1 - u) + 2 + 2 * (2 ^ (n' + 1) - 1) by omega,
        W, ListBlank.append_assoc]
      exact more
    · refine ⟨_, N1, N2, fun h => by omega, fun d v r hv hb => ?_⟩
      have T : (gamma (n + 1) u).tail = List.replicate (3 * n) 0 ++ [0, 1] := by
        rw [show u = 2 ^ n + 0 by omega, gamma_high n 0 (by omega) Pn, gamma_zero, tail_zeros]
      rw [T, ListBlank.append_assoc]
      have more := count_up n d (2 ^ n - 1) v ([0, 1] +> r) (by omega) (by omega) hv (by omega)
      rw [show v + 2 * (2 ^ (n + 1) - 1 - u) = v + 2 * (2 ^ n - 1) by omega,
        W, ListBlank.append_assoc]
      exact more
    · obtain ⟨bs, L1, M1, _, R⟩ := ih (u - 2 ^ n) (by omega) (by omega)
      refine ⟨bs ++ [false], by simp [L1], by rw [marks_append, M1]; rfl,
        fun _ => ⟨bs, rfl⟩, fun d v r hv hb => ?_⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        refine Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero fun h => ?_)
        rw [h, pow_zero] at C
        rw [h, Nat.zero_add, pow_one] at h1
        omega
      have T : (gamma (n' + 1 + 1) u).tail =
          (gamma (n' + 1) (u - 2 ^ (n' + 1))).tail ++ [0, 0, 1] := by
        have e := gamma_high (n' + 1) (u - 2 ^ (n' + 1)) (by omega) (by omega)
        rw [show 2 ^ (n' + 1) + (u - 2 ^ (n' + 1)) = u by ring] at e
        rw [e]
        rfl
      rw [T, ListBlank.append_assoc]
      refine (R d v _ hv (by omega)).trans ?_
      rw [show v + 2 * (2 ^ (n' + 1) - 1 - (u - 2 ^ (n' + 1))) =
        v + 2 * (2 ^ (n' + 1 + 1) - 1 - u) by omega, word_append, ListBlank.append_assoc]
      exact ReachesStar.refl _ _

private theorem bump (f d : ℕ) (u y v : ℤ) (hu0 : 0 < u) (hu : u < 2 ^ f)
    (hy0 : 2 ^ f ≤ y) (hy : y < 2 * 2 ^ f) (hv : 1 ≤ v) (hb : v + 2 * (y - u) ≤ 2 ^ d) :
    ReachesStar target (ecfg (2 ^ (d + 1) - v) ((gamma f u).tail +> default))
      (ecfg (2 ^ (d + 1) - (v + 2 * (y - u))) (gamma f (y - 2 ^ f) +> ([0, 1] +> default))) := by
  obtain ⟨bs, L1, M1, _, R⟩ := fill f u hu0 hu
  refine (R d v _ hv (by omega)).trans ?_
  have inc := inc_step d (v + 2 * (2 ^ f - 1 - u)) bs default (by omega) (by omega) (by omega)
  rw [rep_blank, M1, L1] at inc
  refine inc.to_star.trans ?_
  have more := count_up f d (y - 2 ^ f) (v + 2 * (2 ^ f - 1 - u) + 2) (hcode 1 +> default)
    (by omega) (by omega) (by omega) (by omega)
  rw [show v + 2 * (y - u) = v + 2 * (2 ^ f - 1 - u) + 2 + 2 * (y - 2 ^ f) by ring]
  exact more

private theorem low_zero (n : ℕ) (y : ℤ) (r : ListBlank (Fin 2)) (h0 : 0 ≤ y) (h1 : y < 2 ^ n - 1) :
    ∃ (t : ℕ) (rest : ListBlank (Fin 2)),
      gamma n y +> r = word (List.replicate t false) +> rep 0 3 rest ∧
      rep 0 (3 * t) ([0, 1] +> rest) = (gamma n (y + 1)).tail +> r := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero] at h1
    omega
  | succ n ih =>
    have P := two_pow_succ n
    by_cases Od : y % 2 = 1
    · obtain ⟨t, rest, A1, A2⟩ := ih (y / 2) (by omega) (by omega)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        refine Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero fun h => ?_)
        rw [h] at h1
        omega
      refine ⟨t + 1, rest, ?_, ?_⟩
      · rw [gamma_succ, ite_eq_left Od]
        change O >> O >> I >> (gamma (n' + 1) (y / 2) +> r) = _
        rw [A1]
        rfl
      · rw [show 3 * (t + 1) = 3 + 3 * t by omega, rep_add, A2, gamma_succ (n' + 1),
          show (y + 1) % 2 = 0 by omega, show (y + 1) / 2 = y / 2 + 1 by omega]
        rfl
    · refine ⟨0, gamma n (y / 2) +> r, ?_, ?_⟩
      · rw [gamma_succ, ite_eq_right Od]
        rfl
      · rw [gamma_succ, show (y + 1) % 2 = 1 by omega, show (y + 1) / 2 = y / 2 by omega]
        rfl

private theorem merge (f d : ℕ) (y : ℤ) (hd : 1 ≤ d) (hf : f + 1 ≤ d) (hy0 : 0 ≤ y)
    (hy : y < 2 ^ f) :
    ReachesPlus target (ecfg (2 ^ d + 1) (gamma f y +> ([0, 1] +> default)))
      (ecfg (2 ^ (d + 1 + 1) - 2 * (2 ^ f - y)) (rep 0 (3 * (f + 1)) ([1] +> default))) := by
  have P : 2 * (2 : ℤ) ^ f ≤ 2 ^ d := by
    rw [← two_pow_succ]
    exact pow_le_pow_right₀ (by omega) hf
  have P2 := two_pow_succ d
  by_cases C : y = 2 ^ f - 1
  · have T : gamma f y +> ([0, 1] +> default) =
        word (List.replicate f false ++ [true]) +> rep 0 3 default := by
      rw [C, gamma_ones, word_append, ListBlank.append_assoc, rep_blank]
      rfl
    rw [T]
    have inc := inc_one d (List.replicate f false ++ [true]) default hd
      (by rw [marks_append, marks_false]; rfl)
    rw [marks_append, marks_false, List.length_append, List.length_replicate] at inc
    rw [show 2 * (2 ^ f - y) = 2 by omega]
    exact inc
  · obtain ⟨t, rest, A1, A2⟩ := low_zero f y ([0, 1] +> default) hy0 (by omega)
    rw [A1]
    have inc := inc_one d (List.replicate t false) rest hd (by rw [marks_false]; omega)
    rw [marks_false, List.length_replicate, show hcode (0 + 1) = [0, 1] from rfl, A2] at inc
    refine inc.trans_star ?_
    obtain ⟨bs, L1, M1, _, R⟩ := fill f (y + 1) (by omega) (by omega)
    refine (R (d + 1) 2 _ (by omega) (by omega)).trans ?_
    have T : word bs +> ([0, 1] +> default) = word (bs ++ [true]) +> rep 0 3 default := by
      rw [word_append, ListBlank.append_assoc, rep_blank]
      rfl
    rw [T]
    have step := inc_step (d + 1) (2 + 2 * (2 ^ f - 1 - (y + 1))) (bs ++ [true]) default
      (by omega) (by omega) (by rw [marks_append, M1]; rfl)
    rw [marks_append, M1, List.length_append, L1] at step
    rw [show 2 * (2 ^ f - y) = 2 + 2 * (2 ^ f - 1 - (y + 1)) + 2 by ring]
    exact step.to_star

private theorem pow2_natCast (n : ℕ) : pow2 n = 2 ^ n := by
  rw [pow2, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

private theorem pow2_of_eq (x : ℤ) (n : ℕ) (h : x = n) : pow2 x = 2 ^ n := by
  rw [h, pow2_natCast]

private theorem finish_return (d : ℕ) (v a : ℤ) (bs : List Bool) (z : ReadingStart)
    (hbs : bs = [] ∨ ∃ bs', bs = bs' ++ [false]) (ha : a = onesOf bs + 1)
    (hret : ret d v a = some z) :
    ReachesPlus target (ecfg (2 ^ (d + 1) - v) (word bs +> ([1] +> default))) (config z) := by
  unfold ret at hret
  split_ifs at hret with C
  obtain ⟨C1, C2, C3, C4, C5, C6⟩ := C
  obtain rfl := Option.some.inj hret
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, retJ a = J := ⟨(retJ a).toNat, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  obtain ⟨nn, hnn⟩ : ∃ nn, nn = d + (j + 1) + 1 := ⟨_, rfl⟩
  have En : retN d a = nn := by
    unfold retN
    omega
  have Ej : retJ a - 1 = j := by omega
  have En1 : retN d a - 1 = (d + j + 1 : ℕ) := by omega
  have PJ := two_pow_succ j
  have Pj := two_pow_pos' j
  have Pd := two_pow_succ d
  have Pd0 := two_pow_pos' d
  have Pm := two_pow_pos' (d + j + 1)
  have Pn : (2 : ℤ) ^ nn = 2 * 2 ^ (d + j + 1) := by
    rw [hnn, ← two_pow_succ]
    congr 1
  have Pn1 := two_pow_succ nn
  have Pnd : (2 : ℤ) ^ nn = 2 ^ (d + 1) * 2 ^ (j + 1) := by
    rw [hnn, ← pow_add]
    congr 1
    omega
  rw [pow2_of_eq _ d rfl] at C2
  rw [pow2_of_eq _ nn En, retT, pow2_of_eq _ (j + 1) hJ] at C4
  obtain ⟨A, hA⟩ : ∃ A, A = (2 : ℤ) ^ j * (2 ^ (d + 1) - 2 * v + 1) := ⟨_, rfl⟩
  have EA : (retStart d v a).A = A := by
    change pow2 (retJ a - 1) * (pow2 (d + 1) - 2 * v + 1) = A
    rw [pow2_of_eq _ j Ej, pow2_of_eq _ (d + 1) (by omega), hA]
  rw [EA] at C5 C6
  rw [pow2_of_eq _ _ En1] at C6
  have Et2 : (2 * v - 1) * 2 ^ (j + 1) = 2 ^ nn - 2 * A := by
    rw [Pnd, hA, PJ]
    ring
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = 2 ^ (d + 1) - v :=
    ⟨(2 ^ (d + 1) - v).toNat, by omega⟩
  have hn0 : 0 < n := by omega
  have Vn : nextNum n = 2 * n := by
    rw [nextNum, ite_eq_right (by omega)]
  have hbeta : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have Ea : a = 2 * retJ a + a % 2 := by
    unfold retJ
    omega
  have run := run_H (2 ^ (d + 1) - v) bs default hbs
  have en : (2 ^ (d + 1) - v).toNat = n := by omega
  rw [en] at run
  change ReachesPlus target (ecfg (2 ^ (d + 1) - v) (word bs +> (I >> default))) _
  refine run.trans_star ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ (j + 1) * (nextNum n + 1) - 1 := ⟨_, rfl⟩
  have MZ : (M : ℤ) = 2 ^ (nn + 1) - (2 * v - 1) * 2 ^ (j + 1) - 1 := by
    have h : 1 ≤ 2 ^ (j + 1) * (nextNum n + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    rw [hM, Vn, Nat.cast_sub (Vn ▸ h), Pn1, Pnd]
    push_cast
    rw [hn]
    ring
  have Mnat : (M : ℤ).toNat = M := Int.toNat_natCast M
  rcases hbeta with hb | hb
  · have Ea' : onesOf bs + 1 = 2 * (j + 1) := by omega
    have first := B_even (j + 1) n default
    rw [zero_blank, zero_blank, ← hM] at first
    rw [Ea']
    have z0 : (0 : Fin 2) >> (O >> default) = (default : ListBlank (Fin 2)) := by
      rw [zero_blank, zero_blank]
    have peel := peel_nonpow (M : ℤ) nn default (by omega) (by omega)
    rw [z0, zero_blank, bcfg, Mnat,
      show (M : ℤ) - 1 = 2 ^ (nn + 1) - ((2 * v - 1) * 2 ^ (j + 1) + 2) by omega] at peel
    refine (first.trans peel).to_star.trans ?_
    have more := count_up nn nn (A - 1) ((2 * v - 1) * 2 ^ (j + 1) + 2) default
      (by omega) (by omega) (by omega) (by omega)
    rw [rep_blank] at more
    refine more.trans ?_
    have Zm : (retStart d v a).M = nn := by
      change retN d a + retBeta a = nn
      rw [En, retBeta, hb, Int.add_zero]
    have Zp : (retStart d v a).p = (d + j + 1 : ℕ) := by
      change retN d a + retBeta a - 1 = (d + j + 1 : ℕ)
      rw [retBeta, hb, Int.add_zero, En1]
    have Zh : (retStart d v a).h = .blank := by
      change (if retBeta a = 1 then Mark.S else Mark.blank) = Mark.blank
      rw [retBeta, hb, ite_eq_right (by omega)]
    unfold config
    rw [Zm, Zp, Zh, EA, pow2_natCast, Int.toNat_natCast,
      show 2 ^ (nn + 1) - ((2 * v - 1) * 2 ^ (j + 1) + 2 + 2 * (A - 1)) = 2 ^ nn by omega,
      gamma_extend (d + j + 1) nn (A - 1) (by omega) (by omega) (by omega)]
    exact ReachesStar.refl _ _
  · have Ea' : onesOf bs + 1 = 2 * (j + 1) + 1 := by omega
    have first := B_odd (j + 1) n default
    rw [zero_blank, zero_blank, ← hM] at first
    rw [Ea']
    have eM : ecfg (2 ^ (nn + 1) - ((2 * v - 1) * 2 ^ (j + 1) + 1)) default =
        (I >> leftNat M) {{4}}> default := by
      rw [ecfg, show (2 : ℤ) ^ (nn + 1) - ((2 * v - 1) * 2 ^ (j + 1) + 1) = (M : ℤ) by omega,
        Mnat]
    rw [← eM] at first
    refine first.to_star.trans ?_
    have more := count_up nn nn (A - 1) ((2 * v - 1) * 2 ^ (j + 1) + 1) default
      (by omega) (by omega) (by omega) (by omega)
    rw [rep_blank] at more
    refine more.trans ?_
    rw [show 2 ^ (nn + 1) - ((2 * v - 1) * 2 ^ (j + 1) + 1 + 2 * (A - 1)) = 2 ^ nn + 1 by omega]
    obtain ⟨t, rest, A1, A2⟩ := low_zero nn (A - 1) default (by omega) (by omega)
    rw [A1]
    have inc := inc_one nn (List.replicate t false) rest (by omega) (by rw [marks_false]; omega)
    rw [marks_false, List.length_replicate, show hcode (0 + 1) = [0, 1] from rfl, A2,
      show A - 1 + 1 = A by ring] at inc
    refine inc.to_star.trans ?_
    have P2 := two_pow_succ (nn + 1)
    have last := bump nn (nn + 1) A (2 ^ nn + (A - 1)) 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    refine last.trans ?_
    have Zm : (retStart d v a).M = (nn + 1 : ℕ) := by
      change retN d a + retBeta a = (nn + 1 : ℕ)
      rw [En, retBeta, hb]
      rfl
    have Zp : (retStart d v a).p = nn := by
      change retN d a + retBeta a - 1 = nn
      rw [En, retBeta, hb, Int.add_sub_cancel]
    have Zh : (retStart d v a).h = .S := by
      change (if retBeta a = 1 then Mark.S else Mark.blank) = Mark.S
      rw [retBeta, hb, ite_eq_left rfl]
    unfold config
    rw [Zm, Zp, Zh, EA, pow2_natCast, toNat_two_pow, Int.toNat_natCast,
      show 2 ^ (nn + 1 + 1) - (2 + 2 * (2 ^ nn + (A - 1) - A)) = 2 ^ (nn + 1) by omega,
      show 2 ^ nn + (A - 1) - 2 ^ nn = A - 1 by ring, ecfg, toNat_two_pow]
    exact ReachesStar.refl _ _

private def digitVal : QDigit → ℕ
  | .one => 1
  | .two => 2
  | .three => 3

private theorem parse_split (y : ℕ) (z : ℤ) (l : List Segment) (u : ℤ)
    (hp : parsePos y z = some (l, u)) (hu : 0 < u) :
    ∃ (m : ℕ) (g : QDigit) (w : ℕ) (t : List Segment),
      y = 2 ^ (2 * m) * (digitVal g + 4 * w) ∧
      l = (z + 2 * m + 2, g) :: t ∧
      (g = .one → parsePos w 0 = some (t, u)) ∧
      (g ≠ .one → t = [] ∧ u = w) := by
  induction y using Nat.strong_induction_on generalizing z l u with
  | _ y ih =>
    unfold parsePos at hp
    split_ifs at hp with h0 h4 h1 h2
    · obtain ⟨m, g, w, t, E1, E2, E3, E4⟩ := ih (y / 4) (by omega) (z + 2) l u hp hu
      refine ⟨m + 1, g, w, t, ?_, ?_, E3, E4⟩
      · rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_right_comm, ← E1]
        omega
      · rw [E2, show z + 2 + 2 * (m : ℤ) + 2 = z + 2 * ((m + 1 : ℕ) : ℤ) + 2 by push_cast; ring]
    · obtain ⟨⟨l', u'⟩, hr, he⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨0, .one, y / 4, l', ?_, ?_, fun _ => hr, fun h => absurd rfl h⟩
      · simp only [digitVal, Nat.mul_zero, pow_zero, Nat.one_mul]
        omega
      · rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      refine ⟨0, .two, y / 4, [], ?_, ?_, by simp, fun _ => ⟨rfl, rfl⟩⟩
      · simp only [digitVal, Nat.mul_zero, pow_zero, Nat.one_mul]
        omega
      · rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      refine ⟨0, .three, y / 4, [], ?_, ?_, by simp, fun _ => ⟨rfl, rfl⟩⟩
      · simp only [digitVal, Nat.mul_zero, pow_zero, Nat.one_mul]
        omega
      · rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]

private theorem segLen_cons (s : Segment) (l : List Segment) : segLen (s :: l) = s.1 + segLen l :=
  List.sum_cons

private theorem parse_len (u : ℤ) (hu : 0 < u) (y : ℕ) (l : List Segment)
    (hp : parsePos y 0 = some (l, u)) : (∃ c : ℕ, segLen l = 2 * c) ∧ l ≠ [] := by
  induction y using Nat.strong_induction_on generalizing l with
  | _ y ih =>
    obtain ⟨m, g, w, t, E1, rfl, E3, E4⟩ := parse_split y 0 l u hp hu
    refine ⟨?_, List.cons_ne_nil _ _⟩
    rw [segLen_cons]
    by_cases hg : g = .one
    · have hw : w < y := by
        have h : 1 * (digitVal g + 4 * w) ≤ y := by
          rw [E1]
          exact Nat.mul_le_mul_right _ Nat.one_le_two_pow
        have h' : 0 < digitVal g := by cases g <;> decide
        omega
      obtain ⟨⟨c, hc⟩, _⟩ := ih w hw t (E3 hg)
      exact ⟨m + 1 + c, by rw [hc]; push_cast; ring⟩
    · obtain ⟨rfl, _⟩ := E4 hg
      exact ⟨m + 1, by rw [show segLen [] = 0 from rfl]; push_cast; ring⟩

private theorem zero_gamma_split (k r : ℕ) (y : ℤ) (s : ListBlank (Fin 2)) :
    O >> (gamma (k + 1 + r) (2 ^ k * (2 * y + 1)) +> s) =
      rep 0 (3 * (k + 1)) (I >> (gamma r y +> s)) := by
  have low : gamma k (2 ^ k * (2 * y + 1)) = List.replicate (3 * k) 0 := by
    rw [← gamma_zero, ← gamma_period k 0 (2 * y + 1), Int.zero_add]
  have high : (2 : ℤ) ^ k * (2 * y + 1) / 2 ^ k = 1 + 2 * y := by
    have := two_pow_pos' k
    rw [Int.mul_ediv_cancel_left _ (by omega)]
    ring
  have e : gamma (k + 1 + r) (2 ^ k * (2 * y + 1)) =
      List.replicate (3 * k) 0 ++ (0 :: 0 :: 1 :: gamma r y) := by
    rw [show k + 1 + r = k + (r + 1) by omega, gamma_app, low, high, gamma_succ,
      show (1 + 2 * y) % 2 = 1 by omega, show (1 + 2 * y) / 2 = y by omega, ite_eq_left rfl]
  rw [e, ListBlank.append_assoc]
  change O >> rep 0 (3 * k) (O >> O >> I >> (gamma r y +> s)) = _
  rw [rep_cons, rep_cons]
  rfl

private theorem segment_start (k r d : ℕ) (y v : ℤ) (s : ListBlank (Fin 2))
    (hv : 1 ≤ v) (hw : v + 2 * (2 ^ (k + 1) - 1) ≤ 2 ^ d) :
    ∃ n : ℕ, (n : ℤ) = 2 ^ (d + 1) - (v + 2 * (2 ^ (k + 1) - 1)) ∧ 0 < n ∧
      ReachesPlus target
        (ecfg (2 ^ (d + 1) - v) (rep 0 (3 * (k + 1)) (I >> (gamma (r + 1) y +> s))))
        ((O >> rep 1 (3 * (k + 1) + 1) (leftNat n)) {{1}}>
          (O >> O >> (gamma (r + 1) y).tail.tail +> s)) := by
  have Pk := two_pow_pos' k
  have Pk1 := two_pow_succ k
  have Pd := two_pow_succ d
  have Pd0 := two_pow_pos' d
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = 2 ^ (d + 1) - (v + 2 * (2 ^ (k + 1) - 1)) :=
    ⟨(2 ^ (d + 1) - (v + 2 * (2 ^ (k + 1) - 1))).toNat, by omega⟩
  refine ⟨n, hn, by omega, ?_⟩
  have up := count_up (k + 1) d (2 ^ (k + 1) - 1) v (I >> (gamma (r + 1) y +> s))
    (by omega) (by omega) hv hw
  rw [gamma_ones] at up
  refine up.trans_plus ?_
  have run := run_H (2 ^ (d + 1) - (v + 2 * (2 ^ (k + 1) - 1))) (List.replicate (k + 1) false)
    (gamma (r + 1) y +> s) (Or.inr ⟨List.replicate k false, List.replicate_succ'⟩)
  rw [onesOf_false, show (2 ^ (d + 1) - (v + 2 * (2 ^ (k + 1) - 1))).toNat = n by omega] at run
  exact run

private theorem segment_full (k r d J : ℕ) (y v : ℤ) (s : ListBlank (Fin 2))
    (hv : 1 ≤ v) (hw : v + 2 * (2 ^ (k + 1) - 1) ≤ 2 ^ d) (hJ : 3 * (k + 1) = 2 * J) :
    ReachesPlus target
      (ecfg (2 ^ (d + 1) - v) (rep 0 (3 * (k + 1)) (I >> (gamma (r + 1) y +> s))))
      (ecfg (2 ^ (d + J + 1 + 1) - ((2 * (v + 2 * (2 ^ (k + 1) - 1)) - 1) * 2 ^ J + 1))
        ((gamma (r + 1) y).tail +> s)) := by
  obtain ⟨n, hn, hn0, run⟩ := segment_start k r d y v s hv hw
  refine run.trans ?_
  rw [hJ]
  have go := B_odd J n ((gamma (r + 1) y).tail.tail +> s)
  have e : ((2 : ℤ) ^ (d + J + 1 + 1) -
      ((2 * (v + 2 * (2 ^ (k + 1) - 1)) - 1) * 2 ^ J + 1)).toNat =
      2 ^ J * (nextNum n + 1) - 1 := by
    have h : 1 ≤ 2 ^ J * (2 * n + 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    have h' : (2 : ℤ) ^ (d + J + 1 + 1) -
        ((2 * (v + 2 * (2 ^ (k + 1) - 1)) - 1) * 2 ^ J + 1) =
        ((2 ^ J * (2 * n + 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h, show d + J + 1 + 1 = (d + 1) + J + 1 by omega, pow_add, pow_add]
      push_cast
      rw [hn]
      ring
    rw [h', Int.toNat_natCast, nextNum, ite_eq_right (by omega)]
  unfold ecfg
  rw [e]
  exact go

private theorem segment_half (k r d J : ℕ) (y v : ℤ) (s : ListBlank (Fin 2))
    (hv : 1 ≤ v) (hw : v + 2 * (2 ^ (k + 1) - 1) ≤ 2 ^ d) (hJ : 3 * (k + 1) + 1 = 2 * J) :
    ReachesPlus target
      (ecfg (2 ^ (d + 1) - v) (rep 0 (3 * (k + 1)) (I >> (gamma (r + 1) y +> s))))
      (bcfg (2 ^ (d + J + 1 + 1) - ((2 * (v + 2 * (2 ^ (k + 1) - 1)) - 1) * 2 ^ J + 1))
        ((gamma (r + 1) y).tail +> s)) := by
  obtain ⟨n, hn, hn0, run⟩ := segment_start k r d y v s hv hw
  refine run.trans ?_
  rw [hJ]
  have go := B_even J n ((gamma (r + 1) y).tail.tail +> s)
  have e : ((2 : ℤ) ^ (d + J + 1 + 1) -
      ((2 * (v + 2 * (2 ^ (k + 1) - 1)) - 1) * 2 ^ J + 1)).toNat =
      2 ^ J * (nextNum n + 1) - 1 := by
    have h : 1 ≤ 2 ^ J * (2 * n + 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    have h' : (2 : ℤ) ^ (d + J + 1 + 1) -
        ((2 * (v + 2 * (2 ^ (k + 1) - 1)) - 1) * 2 ^ J + 1) =
        ((2 ^ J * (2 * n + 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h, show d + J + 1 + 1 = (d + 1) + J + 1 by omega, pow_add, pow_add]
      push_cast
      rw [hn]
      ring
    rw [h', Int.toNat_natCast, nextNum, ite_eq_right (by omega)]
  unfold bcfg
  rw [e]
  exact go

private theorem segEta_cons (s : Segment) (t : List Segment) (ht : t ≠ []) :
    segEta (s :: t) = segEta t := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil ht
  simp [segEta]

private theorem segSum_cons (b : ℤ) (s : Segment) (t : List Segment) (c K : ℕ)
    (hc : segLen (s :: t) = 2 * c) (hK : segK s = K) :
    segSum b (s :: t) = 2 ^ (3 * c) * (2 ^ (K + 2) - b) + segSum 1 t := by
  rw [segSum, pow2_of_eq _ (3 * c) (by omega), pow2_of_eq _ (K + 2) (by omega)]

private theorem readFits_cons (d : ℕ) (v : ℤ) (s : Segment) (t : List Segment) (K J : ℕ)
    (hK : segK s = K) (hJ : carryJ K = J)
    (h : readFits false d v (s :: t) = true) :
    v + 2 * (2 ^ K - 1) ≤ 2 ^ d ∧
    (2 * (v + 2 * (2 ^ K - 1)) - 1) * 2 ^ J + 1 + 2 < 2 ^ (d + J + 1) ∧
    (match s.2 with
      | .one => readFits false (d + J + 1 : ℕ)
          ((2 * (v + 2 * (2 ^ K - 1)) - 1) * 2 ^ J + 1 + 1) t
      | .two => readFits false (d + J + 1 : ℕ) ((2 * (v + 2 * (2 ^ K - 1)) - 1) * 2 ^ J + 1) t
      | .three => readFits false (d + J + 1 + 1 : ℕ)
          (2 * ((2 * (v + 2 * (2 ^ K - 1)) - 1) * 2 ^ J + 1) + 2) t) = true := by
  have Ew : addV false (segK s) v = v + 2 * (2 ^ K - 1) := by
    change v + 2 * (pow2 (segK s) - 1) = _
    rw [pow2_of_eq _ K hK]
  have Ev : ∀ w, carryV (segK s) w = (2 * w - 1) * 2 ^ J + 1 := by
    intro w
    rw [carryV, pow2_of_eq (carryJ (segK s)) J (by rw [hK, hJ])]
  have Ed : carryD (segK s) d = (d + J + 1 : ℕ) := by
    rw [carryD, hK, hJ]
    push_cast
    ring
  rw [readFits] at h
  simp only [Ew, Ev, Ed, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [pow2_natCast, pow2_natCast] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem readFits_nil (d : ℕ) (v : ℤ) (h : readFits false d v [] = true) : v ≤ 2 ^ d := by
  rw [readFits, decide_eq_true_eq, pow2_natCast] at h
  exact h

private theorem read_loop (l : List Segment) (y : ℕ) (u : ℤ) (n' d c : ℕ) (v : ℤ)
    (s : ListBlank (Fin 2)) (hp : parsePos y 0 = some (l, u)) (hu0 : 0 < u) (hu : u < 2 ^ n')
    (hv : 1 ≤ v) (hf : readFits false d v l = true) (hc : segLen l = 2 * c) :
    ReachesPlus target (ecfg (2 ^ (d + 1) - v) (O >> (gamma (2 * c + n') y +> s)))
      (ecfg (2 ^ (d + 3 * c + 1 + 1) - (segEta l + (2 * v - 4) * 2 ^ (3 * c) + segSum 1 l))
        ((gamma n' u).tail +> s)) ∧
    1 ≤ segEta l + (2 * v - 4) * 2 ^ (3 * c) + segSum 1 l ∧
    segEta l + (2 * v - 4) * 2 ^ (3 * c) + segSum 1 l ≤ 2 ^ (d + 3 * c + 1) := by
  induction l generalizing y d c v with
  | nil => exact absurd rfl (parse_len u hu0 y [] hp).2
  | cons sg l ih =>
    obtain ⟨m, g, w, t, E1, E2, E3, E4⟩ := parse_split y 0 (sg :: l) u hp hu0
    obtain ⟨rfl, rfl⟩ := List.cons.inj E2
    obtain ⟨n0, rfl⟩ : ∃ n0, n' = n0 + 1 := by
      refine Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero fun h => ?_)
      rw [h, pow_zero] at hu
      omega
    cases g with
    | one =>
      have hpw : parsePos w 0 = some (l, u) := E3 rfl
      obtain ⟨⟨c', hc'⟩, hne⟩ := parse_len u hu0 w l hpw
      have hcc : c = m + 1 + c' := by
        have h := hc
        rw [segLen_cons, hc'] at h
        dsimp only at h
        omega
      obtain ⟨hw, hsmall, hrest⟩ := readFits_cons d v _ l (2 * m + 1) (3 * m + 2)
        (by simp only [segK]; push_cast; ring) (by unfold carryJ; omega) hf
      dsimp only at hrest
      obtain ⟨v', hv'⟩ : ∃ v' : ℤ,
          v' = (2 * (v + 2 * (2 ^ (2 * m + 1) - 1)) - 1) * 2 ^ (3 * m + 2) + 1 := ⟨_, rfl⟩
      rw [← hv'] at hsmall hrest
      have Pk := two_pow_succ (2 * m)
      have Pk0 := two_pow_pos' (2 * m)
      have Pj0 := two_pow_pos' (3 * m + 2)
      have Pd' := two_pow_succ (d + (3 * m + 2) + 1)
      have Pd0 := two_pow_pos' (d + (3 * m + 2) + 1)
      have hv2 : 2 ≤ v' := by
        have h : (1 : ℤ) * 2 ^ (3 * m + 2) ≤
            (2 * (v + 2 * (2 ^ (2 * m + 1) - 1)) - 1) * 2 ^ (3 * m + 2) :=
          Int.mul_le_mul_of_nonneg_right (by omega) Pj0.le
        omega
      obtain ⟨R, B1, B2⟩ := ih w (d + (3 * m + 2) + 1) c' (v' + 1) hpw (by omega) hrest hc'
      have Df : d + (3 * m + 2) + 1 + 3 * c' + 1 = d + 3 * c + 1 := by omega
      have Vf : segEta ((0 + 2 * (m : ℤ) + 2, QDigit.one) :: l) + (2 * v - 4) * 2 ^ (3 * c) +
          segSum 1 ((0 + 2 * (m : ℤ) + 2, QDigit.one) :: l) =
          segEta l + (2 * (v' + 1) - 4) * 2 ^ (3 * c') + segSum 1 l := by
        rw [segEta_cons _ _ hne, segSum_cons 1 _ _ c (2 * m + 1) hc
          (by simp only [segK]; push_cast; ring)]
        have e1 : (2 : ℤ) ^ (3 * c) = 2 ^ (3 * m + 3) * 2 ^ (3 * c') := by
          rw [← pow_add]
          congr 1
          omega
        have e2 : (2 : ℤ) ^ (2 * m + 1 + 2) = 4 * 2 ^ (2 * m + 1) := by
          rw [pow_add]
          ring
        have e3 : (2 : ℤ) ^ (3 * m + 3) = 2 * 2 ^ (3 * m + 2) := two_pow_succ _
        rw [e1, e2, e3, hv']
        ring
      rw [Vf, ← Df]
      refine ⟨?_, B1, B2⟩
      have Ey : (y : ℤ) = 2 ^ (2 * m) * (2 * (2 * w) + 1) := by
        rw [E1]
        simp only [digitVal]
        push_cast
        ring
      have Elen : 2 * c + (n0 + 1) = 2 * m + 1 + (2 * c' + (n0 + 1) + 1) := by omega
      rw [Ey, Elen, zero_gamma_split]
      have seg := segment_half (2 * m) (2 * c' + (n0 + 1)) d (3 * m + 2) (2 * w) v s hv hw
        (by omega)
      rw [← hv'] at seg
      have T : (gamma (2 * c' + (n0 + 1) + 1) (2 * (w : ℤ))).tail +> s =
          O >> O >> (gamma (2 * c' + (n0 + 1)) w +> s) := by
        rw [gamma_succ, show 2 * (w : ℤ) % 2 = 0 by omega, show 2 * (w : ℤ) / 2 = w by omega]
        rfl
      rw [T] at seg
      refine seg.trans ?_
      have peel := peel_nonpow (2 ^ (d + (3 * m + 2) + 1 + 1) - v') (d + (3 * m + 2) + 1)
        (gamma (2 * c' + (n0 + 1)) w +> s) (by omega) (by omega)
      rw [show (2 : ℤ) ^ (d + (3 * m + 2) + 1 + 1) - v' - 1 =
        2 ^ (d + (3 * m + 2) + 1 + 1) - (v' + 1) by ring] at peel
      exact peel.trans R
    | two =>
      obtain ⟨rfl, rfl⟩ := E4 (by decide)
      have hcc : c = m + 1 := by
        have h := hc
        rw [segLen_cons, show segLen [] = 0 from rfl] at h
        dsimp only at h
        omega
      subst hcc
      have hK : segK (0 + 2 * (m : ℤ) + 2, QDigit.two) = (2 * m + 2 : ℕ) := by
        simp only [segK]
        push_cast
        ring
      obtain ⟨hw, hsmall, hrest⟩ := readFits_cons d v _ [] (2 * m + 2) (3 * m + 3)
        hK (by unfold carryJ; omega) hf
      replace hrest := readFits_nil _ _ hrest
      obtain ⟨v', hv'⟩ : ∃ v' : ℤ,
          v' = (2 * (v + 2 * (2 ^ (2 * m + 2) - 1)) - 1) * 2 ^ (3 * m + 3) + 1 := ⟨_, rfl⟩
      rw [← hv'] at hsmall hrest
      have Pk0 := two_pow_pos' (2 * m + 2)
      have Pj0 := two_pow_pos' (3 * m + 3)
      have hv1 : 1 ≤ v' := by
        have h : 0 ≤ (2 * (v + 2 * (2 ^ (2 * m + 2) - 1)) - 1) * 2 ^ (3 * m + 3) :=
          Int.mul_nonneg (by omega) (by omega)
        omega
      have Df : d + (3 * m + 3) + 1 = d + 3 * (m + 1) + 1 := by omega
      have Vf : segEta [(0 + 2 * (m : ℤ) + 2, QDigit.two)] + (2 * v - 4) * 2 ^ (3 * (m + 1)) +
          segSum 1 [(0 + 2 * (m : ℤ) + 2, QDigit.two)] = v' := by
        rw [segSum_cons 1 _ _ (m + 1) (2 * m + 2) hc hK,
          show segEta [(0 + 2 * (m : ℤ) + 2, QDigit.two)] = 1 from rfl,
          show segSum 1 [] = 0 from rfl]
        have e2 : (2 : ℤ) ^ (2 * m + 2 + 2) = 4 * 2 ^ (2 * m + 2) := by
          rw [pow_add]
          ring
        rw [show 3 * (m + 1) = 3 * m + 3 by omega, e2, hv']
        ring
      rw [Vf, ← Df]
      refine ⟨?_, hv1, hrest⟩
      have Ey : (y : ℤ) = 2 ^ (2 * m + 1) * (2 * w + 1) := by
        rw [E1, two_pow_succ]
        simp only [digitVal]
        push_cast
        ring
      have Elen : 2 * (m + 1) + (n0 + 1) = 2 * m + 1 + 1 + (n0 + 1) := by omega
      rw [Ey, Elen, zero_gamma_split]
      have seg := segment_full (2 * m + 1) n0 d (3 * m + 3) w v s hv hw (by omega)
      rw [show 2 * m + 1 + 1 = 2 * m + 2 from rfl, ← hv'] at seg
      exact seg
    | three =>
      obtain ⟨rfl, rfl⟩ := E4 (by decide)
      have hcc : c = m + 1 := by
        have h := hc
        rw [segLen_cons, show segLen [] = 0 from rfl] at h
        dsimp only at h
        omega
      subst hcc
      have hK : segK (0 + 2 * (m : ℤ) + 2, QDigit.three) = (2 * m + 1 : ℕ) := by
        simp only [segK]
        push_cast
        ring
      obtain ⟨hw, hsmall, hrest⟩ := readFits_cons d v _ [] (2 * m + 1) (3 * m + 2)
        hK (by unfold carryJ; omega) hf
      replace hrest := readFits_nil _ _ hrest
      obtain ⟨v', hv'⟩ : ∃ v' : ℤ,
          v' = (2 * (v + 2 * (2 ^ (2 * m + 1) - 1)) - 1) * 2 ^ (3 * m + 2) + 1 := ⟨_, rfl⟩
      rw [← hv'] at hsmall hrest
      have Pk := two_pow_succ (2 * m)
      have Pk0 := two_pow_pos' (2 * m)
      have Pj0 := two_pow_pos' (3 * m + 2)
      have Pd' := two_pow_succ (d + (3 * m + 2) + 1)
      have Pd0 := two_pow_pos' (d + (3 * m + 2) + 1)
      have hv2 : 2 ≤ v' := by
        have h : (1 : ℤ) * 2 ^ (3 * m + 2) ≤
            (2 * (v + 2 * (2 ^ (2 * m + 1) - 1)) - 1) * 2 ^ (3 * m + 2) :=
          Int.mul_le_mul_of_nonneg_right (by omega) Pj0.le
        omega
      have Df : d + (3 * m + 2) + 1 + 1 = d + 3 * (m + 1) + 1 := by omega
      have Vf : segEta [(0 + 2 * (m : ℤ) + 2, QDigit.three)] + (2 * v - 4) * 2 ^ (3 * (m + 1)) +
          segSum 1 [(0 + 2 * (m : ℤ) + 2, QDigit.three)] = 2 * v' + 2 := by
        rw [segSum_cons 1 _ _ (m + 1) (2 * m + 1) hc hK,
          show segEta [(0 + 2 * (m : ℤ) + 2, QDigit.three)] = 4 from rfl,
          show segSum 1 [] = 0 from rfl]
        have e2 : (2 : ℤ) ^ (2 * m + 1 + 2) = 4 * 2 ^ (2 * m + 1) := by
          rw [pow_add]
          ring
        have e3 : (2 : ℤ) ^ (3 * m + 3) = 2 * 2 ^ (3 * m + 2) := two_pow_succ _
        rw [show 3 * (m + 1) = 3 * m + 3 by omega, e2, e3, hv']
        ring
      rw [Vf, ← Df]
      refine ⟨?_, by omega, hrest⟩
      have Ey : (y : ℤ) = 2 ^ (2 * m) * (2 * (1 + 2 * w) + 1) := by
        rw [E1]
        simp only [digitVal]
        push_cast
        ring
      have Elen : 2 * (m + 1) + (n0 + 1) = 2 * m + 1 + (n0 + 1 + 1) := by omega
      rw [Ey, Elen, zero_gamma_split]
      have seg := segment_half (2 * m) (n0 + 1) d (3 * m + 2) (1 + 2 * w) v s hv hw (by omega)
      rw [← hv'] at seg
      have T : (gamma (n0 + 1 + 1) (1 + 2 * (w : ℤ))).tail +> s =
          O >> I >> O >> ((gamma (n0 + 1) w).tail +> s) := by
        rw [gamma_succ, show (1 + 2 * (w : ℤ)) % 2 = 1 by omega,
          show (1 + 2 * (w : ℤ)) / 2 = w by omega]
        rfl
      rw [T] at seg
      refine seg.trans ?_
      have one := B_zero_one (2 ^ (d + (3 * m + 2) + 1 + 1) - v') (d + (3 * m + 2) + 1)
        ((gamma (n0 + 1) w).tail +> s) (by omega) (by omega)
      refine one.trans ?_
      have Pd2 := two_pow_succ (d + (3 * m + 2) + 1 + 1)
      have peel := peel_nonpow (2 * (2 ^ (d + (3 * m + 2) + 1 + 1) - v') - 1)
        (d + (3 * m + 2) + 1 + 1) ((gamma (n0 + 1) w).tail.tail +> s) (by omega) (by omega)
      rw [show 2 * ((2 : ℤ) ^ (d + (3 * m + 2) + 1 + 1) - v') - 1 - 1 =
        2 ^ (d + (3 * m + 2) + 1 + 1 + 1) - (2 * v' + 2) by omega] at peel
      exact peel

private theorem readFits_first (M : ℤ) (y : ℕ) (l : List Segment) (u : ℤ)
    (hp : parsePos y 0 = some (l, u)) (hu : 0 < u) :
    readFits true M 0 l = readFits false M 1 l := by
  obtain ⟨m, g, w, t, _, rfl, _, _⟩ := parse_split y 0 l u hp hu
  obtain ⟨K, hK⟩ : ∃ K : ℕ, segK (0 + 2 * (m : ℤ) + 2, g) = K :=
    ⟨(segK (0 + 2 * (m : ℤ) + 2, g)).toNat, by cases g <;> simp only [segK] <;> omega⟩
  have e : addV true (segK (0 + 2 * (m : ℤ) + 2, g)) 0 =
      addV false (segK (0 + 2 * (m : ℤ) + 2, g)) 1 := by
    change pow2 (segK (0 + 2 * (m : ℤ) + 2, g) + 1) - 1 =
      1 + 2 * (pow2 (segK (0 + 2 * (m : ℤ) + 2, g)) - 1)
    rw [pow2_of_eq _ (K + 1) (by rw [hK]; rfl), pow2_of_eq _ K hK, two_pow_succ]
    ring
  simp only [readFits, e]

private theorem read_run (M c n' y : ℕ) (l : List Segment) (u A : ℤ) (s : ListBlank (Fin 2))
    (hA0 : 0 < A) (hA : A < 2 ^ (2 * c + n')) (hAy : A = y)
    (hp : parsePos y 0 = some (l, u)) (hf : readFits true M 0 l = true)
    (hc : segLen l = 2 * c) (hu0 : 0 < u) (hu : u < 2 ^ n') :
    ReachesPlus target (ecfg (2 ^ M) (gamma (2 * c + n') (A - 1) +> s))
      (ecfg (2 ^ (M + 3 * c + 1 + 1) - (segEta l + segSum 3 l)) ((gamma n' u).tail +> s)) ∧
    1 ≤ segEta l + segSum 3 l ∧ segEta l + segSum 3 l ≤ 2 ^ (M + 3 * c + 1) := by
  rw [readFits_first M y l u hp hu0] at hf
  obtain ⟨R, B1, B2⟩ := read_loop l y u n' M c 1 s hp hu0 hu (by omega) hf hc
  obtain ⟨_, hne⟩ := parse_len u hu0 y l hp
  have Vf : segEta l + (2 * 1 - 4) * 2 ^ (3 * c) + segSum 1 l = segEta l + segSum 3 l := by
    obtain ⟨sg, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [segSum, segSum, pow2_of_eq (3 * segLen (sg :: t) / 2) (3 * c) (by omega)]
    ring
  rw [Vf] at R B1 B2
  refine ⟨?_, B1, B2⟩
  obtain ⟨t, rest, A1, A2⟩ :=
    low_zero (2 * c + n') (A - 1) s (by omega) (by omega)
  rw [show A - 1 + 1 = A by ring] at A2
  rw [A1]
  refine (inc_first M _ _).trans ?_
  rw [onesOf_false]
  obtain ⟨n0, hn0⟩ : ∃ n0, 2 * c + n' = n0 + 1 := by
    refine ⟨2 * c + n' - 1, ?_⟩
    have h : 2 * c + n' ≠ 0 := by
      intro h
      rw [h, pow_zero] at hA
      omega
    omega
  have T : rep 0 (3 * t + 3) (I >> rest) = O >> (gamma (2 * c + n') A +> s) := by
    rw [hn0] at A2 ⊢
    rw [tail_gamma, ← A2, show 3 * t + 3 = 2 + (3 * t + 1) by omega, rep_add, rep_add]
    rfl
  rw [T, ← hAy] at *
  exact R

theorem next_run {z z' : ReadingStart} (h : next z = some z') :
    ReachesPlus target (config z) (config z') := by
  unfold next at h
  split_ifs at h with OK
  obtain ⟨o, RD, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨NR, RG⟩ := Option.filter_eq_some_iff.mp h
  simp only [startOk, startInRange, Bool.and_eq_true, decide_eq_true_eq] at OK
  obtain ⟨⟨⟨HA1, HA2⟩, HP⟩, _⟩ := OK
  unfold read parse at RD
  split at RD
  swap
  · exact absurd RD (by simp)
  rename_i l u PA
  dsimp only at RD
  split_ifs at RD with C
  obtain ⟨Cf, Cq, Cu0, Cu⟩ := C
  obtain rfl := Option.some.inj RD
  have hp0 : 0 ≤ z.p := by
    by_contra hneg
    rw [pow2, ite_eq_right hneg] at HA2
    omega
  obtain ⟨p, hp⟩ : ∃ p : ℕ, z.p = p := ⟨z.p.toNat, by omega⟩
  rw [pow2_of_eq _ p hp] at HA2
  have hp1 : 1 ≤ p := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, pow_zero] at HA2
    omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, z.M = M := ⟨z.M.toNat, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, z.A = y := ⟨z.A.toNat, by omega⟩
  rw [show z.A.toNat = y by omega] at PA
  obtain ⟨⟨c, hc⟩, _⟩ := parse_len u Cu0 y l PA
  obtain ⟨lv, hlv⟩ : ∃ lv : ℕ, p = 2 * c + lv := ⟨p - 2 * c, by omega⟩
  have hlv1 : 1 ≤ lv := by omega
  have El : z.p - segLen l = lv := by omega
  rw [pow2_of_eq _ lv El] at Cu
  rw [hM] at Cf
  have Plv := two_pow_pos' lv
  obtain ⟨R1, He1, He2⟩ := read_run M c lv y l u z.A (markWord z.h +> default) HA1
    (hlv ▸ HA2) hy PA Cf hc Cu0 Cu
  have Ec : config z =
      ecfg (2 ^ M) (gamma (2 * c + lv) (z.A - 1) +> (markWord z.h +> default)) := by
    unfold config ecfg
    rw [pow2_of_eq _ M hM, show z.p.toNat = 2 * c + lv by omega]
  rw [Ec]
  refine R1.trans_star ?_
  clear R1
  obtain ⟨D, hD⟩ : ∃ D, D = M + 3 * c + 1 := ⟨_, rfl⟩
  have ED : readD z.M l = (D : ℕ) := by
    unfold readD
    omega
  rw [← hD] at He2 ⊢
  unfold nextRaw at NR
  dsimp only at NR
  rw [ED, El] at NR
  obtain ⟨e, he⟩ : ∃ e, e = segEta l + segSum 3 l := ⟨_, rfl⟩
  rw [show readE l = e from he.symm] at NR
  rw [← he] at He1 He2 ⊢
  have PD := two_pow_succ D
  rcases hh : z.h with _ | _ | _
  · rw [hh] at NR
    dsimp only at NR
    obtain ⟨Y, hY⟩ : ∃ Y, Y = blankY D u e := ⟨_, rfl⟩
    rw [← hY] at NR
    obtain ⟨f, hf⟩ : ∃ f, f = Nat.log2 Y.toNat := ⟨_, rfl⟩
    rw [← hf] at NR
    split_ifs at NR with C Ev FE
    all_goals
      obtain ⟨CY, Cuf, Cf2⟩ := C
      rw [pow2_natCast] at Cuf
      have HY1 : 2 ^ f ≤ Y.toNat := hf ▸ Nat.log2_self_le (by omega)
      have HY2 : Y.toNat < 2 ^ (f + 1) := hf ▸ Nat.lt_log2_self
      have Pf := two_pow_succ f
      have HZ1 : (2 : ℤ) ^ f ≤ Y := by
        have h : ((2 ^ f : ℕ) : ℤ) ≤ (Y.toNat : ℤ) := by exact_mod_cast HY1
        push_cast at h
        omega
      have HZ2 : Y < 2 * 2 ^ f := by
        have h : (Y.toNat : ℤ) < ((2 ^ (f + 1) : ℕ) : ℤ) := by exact_mod_cast HY2
        push_cast at h
        omega
      have hf1 : 1 ≤ f := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0, pow_zero] at Cuf
        omega
      have hD1 : 1 ≤ D := by omega
      have PD1 : (2 : ℤ) ^ D = 2 * 2 ^ (D - 1) := by
        rw [← two_pow_succ]
        congr 1
        omega
      have Hext : (gamma lv u).tail +> default =
          (gamma f u).tail +> (default : ListBlank (Fin 2)) := by
        rcases Nat.le_total f lv with G | G
        · exact tail_gamma_extend f lv u (by omega) Cuf hf1 G
        · exact (tail_gamma_extend lv f u (by omega) Cu hlv1 G).symm
      have EY : Y = 2 ^ (D - 1) + u - (e + 1) / 2 := by
        rw [hY, blankY, pow2_of_eq _ (D - 1) (by omega)]
      rw [show markWord Mark.blank +> (default : ListBlank (Fin 2)) = default from rfl, Hext]
    · have Hb : e + 2 * (Y - u) = 2 ^ D := by omega
      have go := bump f D u Y e Cu0 Cuf HZ1 HZ2 He1 (by omega)
      rw [Hb] at go
      refine go.trans ?_
      obtain rfl := Option.some.inj NR
      unfold config
      dsimp only
      rw [pow2_natCast, pow2_natCast, toNat_two_pow, Int.toNat_natCast,
        show Y + 1 - 2 ^ f - 1 = Y - 2 ^ f by ring, ecfg,
        show (2 : ℤ) ^ (D + 1) - 2 ^ D = 2 ^ D by omega, toNat_two_pow]
      exact ReachesStar.refl _ _
    · have Hb : e + 2 * (Y - u) = 2 ^ D - 1 := by omega
      have go := bump f D u Y e Cu0 Cuf HZ1 HZ2 He1 (by omega)
      rw [Hb, show (2 : ℤ) ^ (D + 1) - (2 ^ D - 1) = 2 ^ D + 1 by omega] at go
      refine go.trans ?_
      have join := merge f D (Y - 2 ^ f) hD1 (by omega) (by omega) (by omega)
      refine join.to_star.trans ?_
      have PY : 2 * (2 : ℤ) ^ f = 2 ^ D := by
        rw [PD1, show D - 1 = f by omega]
      have ES : f + 1 = D := by omega
      rw [ES]
      have up := count_up D (D + 1) Y (2 * (2 ^ f - (Y - 2 ^ f))) ([1] +> default)
        (by omega) (by omega) (by omega) (by omega)
      refine up.trans ?_
      obtain rfl := Option.some.inj NR
      have P2 := two_pow_succ (D + 1)
      unfold config
      dsimp only
      rw [show (D : ℤ) + 1 = (D + 1 : ℕ) by push_cast; ring, pow2_natCast, toNat_two_pow,
        Int.toNat_natCast, show Y + 1 - 1 = Y by ring, ecfg,
        show (2 : ℤ) ^ (D + 1 + 1) - (2 * (2 ^ f - (Y - 2 ^ f)) + 2 * Y) = 2 ^ (D + 1) by omega,
        toNat_two_pow]
      exact ReachesStar.refl _ _
    · have Hb : e + 2 * (Y - u) = 2 ^ D - 1 := by omega
      have go := bump f D u Y e Cu0 Cuf HZ1 HZ2 He1 (by omega)
      rw [Hb, show (2 : ℤ) ^ (D + 1) - (2 ^ D - 1) = 2 ^ D + 1 by omega] at go
      refine go.trans ?_
      have join := merge f D (Y - 2 ^ f) hD1 (by omega) (by omega) (by omega)
      refine join.to_star.trans ?_
      have hfD : D = f + 2 := by omega
      have PY : 4 * (2 : ℤ) ^ f = 2 ^ D := by
        rw [hfD, pow_add]
        ring
      have up := count_up (f + 1) (D + 1) (2 ^ (f + 1) - 1) (2 * (2 ^ f - (Y - 2 ^ f)))
        ([1] +> default) (by omega) (by omega) (by omega) (by omega)
      rw [gamma_ones,
        show 2 * (2 ^ f - (Y - 2 ^ f)) + 2 * (2 ^ (f + 1) - 1) = 2 * (2 ^ D - Y - 1) by omega] at up
      refine up.trans ?_
      refine (finish_return (D + 1) _ (3 * ((D : ℤ) - 1) + 1) _ z'
        (Or.inr ⟨List.replicate f false, List.replicate_succ'⟩)
        (by rw [onesOf_false]; omega) ?_).to_star
      rw [pow2_natCast] at NR
      rw [show ((D + 1 : ℕ) : ℤ) = (D : ℤ) + 1 by push_cast; ring]
      exact NR
  · rw [hh] at NR
    dsimp only at NR
    rw [pow2_natCast] at NR
    have hv : 0 < e + 2 * (3 * 2 ^ lv - u - 1) ∧ e + 2 * (3 * 2 ^ lv - u - 1) ≤ 2 ^ D := by
      have h := NR
      unfold ret at h
      split_ifs at h with C
      rw [pow2_natCast] at C
      exact ⟨C.1, C.2.1⟩
    obtain ⟨bs, L1, M1, _, R⟩ := fill lv u Cu0 Cu
    have go := R D e ([0, 1] +> default) He1 (by omega)
    refine go.trans ?_
    have T : word bs +> ([0, 1] +> default) = word (bs ++ [true]) +> rep 0 3 default := by
      rw [word_append, ListBlank.append_assoc, rep_blank]
      rfl
    rw [T]
    have inc := inc_step D (e + 2 * (2 ^ lv - 1 - u)) (bs ++ [true]) default (by omega)
      (by omega) (by rw [marks_append, M1]; rfl)
    rw [marks_append, M1, List.length_append, L1] at inc
    refine inc.to_star.trans ?_
    have P := two_pow_succ lv
    have up := count_up (lv + 1) D (2 ^ (lv + 1) - 1) (e + 2 * (2 ^ lv - 1 - u) + 2)
      ([1] +> default) (by omega) (by omega) (by omega) (by omega)
    rw [gamma_ones, show e + 2 * (2 ^ lv - 1 - u) + 2 + 2 * (2 ^ (lv + 1) - 1) =
      e + 2 * (3 * 2 ^ lv - u - 1) by omega] at up
    refine up.trans ?_
    exact (finish_return D _ (3 * ((lv : ℤ) + 1) + 1) _ z'
      (Or.inr ⟨List.replicate lv false, List.replicate_succ'⟩)
      (by rw [onesOf_false]; omega) NR).to_star
  · rw [hh] at NR
    dsimp only at NR
    split_ifs at NR with Cu1
    rw [pow2_of_eq _ (lv - 1) (by omega)] at Cu1
    rw [pow2_natCast] at NR
    have hv : 0 < e + 2 * (2 ^ lv - u - 1) ∧ e + 2 * (2 ^ lv - u - 1) ≤ 2 ^ D := by
      have h := NR
      unfold ret at h
      split_ifs at h with C
      rw [pow2_natCast] at C
      exact ⟨C.1, C.2.1⟩
    obtain ⟨bs, L1, M1, Last, R⟩ := fill lv u Cu0 Cu
    have go := R D e ([1] +> default) He1 (by omega)
    rw [show e + 2 * (2 ^ lv - 1 - u) = e + 2 * (2 ^ lv - u - 1) by ring] at go
    refine go.trans ?_
    have P : (2 : ℤ) ^ lv = 2 * 2 ^ (lv - 1) := by
      rw [← two_pow_succ]
      congr 1
      omega
    have OM := ones_marks bs
    exact (finish_return D _ (3 * (lv : ℤ)) _ z' (Or.inr (Last (by omega))) (by omega) NR).to_star

private theorem first_trace :
    ((fun c => c.bind (ConjectureMachines.step machine))^[1776]
        (some ConjectureMachines.init)).map
      (fun c => (c.state, c.tape.head, c.tape.left.toList, c.tape.right.toList)) =
    some (4, 0, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]) := by
  decide +kernel

theorem first_run : ReachesStar target (init []) (config firstStart) := by
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp first_trace
  refine ⟨1776, ?_⟩
  rw [ConjectureMachines.init_toBB, ConjectureMachines.multiStep_toBB, hc, Option.map_some]
  obtain ⟨q, T⟩ := c
  obtain ⟨h, L, R⟩ := T
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, hL, hR⟩ := he
  have mk_eq : ∀ x : List (Fin 2), ListBlank.mk x = x +> default := fun x => by
    rw [show (default : ListBlank (Fin 2)) = ListBlank.mk [] from rfl, ListBlank.append_mk,
      List.append_nil]
  have e : leftNat (pow2 firstStart.M).toNat = O >> rep 1 14 default := by
    rw [show (pow2 firstStart.M).toNat = 2 ^ 6 from rfl, leftNat_pow]
  simp only [ConjectureMachines.Cfg.toBB, ConjectureMachines.Tape.toTuring,
    ConjectureMachines.ListBlank.toTuring, hL, hR, config, e, mk_eq]
  rfl

end BusyBeaver.BB6.W28
