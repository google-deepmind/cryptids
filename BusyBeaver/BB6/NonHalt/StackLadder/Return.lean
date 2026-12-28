module

public import BusyBeaver.BB6.NonHalt.StackLadder.Defs

public section

namespace BusyBeaver.StackLadder

open Relation

private def dbl (L : List ℕ) : List ℕ :=
  L.map (2 * ·)

private def bits : List ℕ → List Bool
  | [] => []
  | a :: L => bits L ++ false :: List.replicate a true

private def code : List ℕ → List Bool
  | [] => []
  | a :: L => true :: (List.replicate a false ++ code L)

private theorem decodeAux_zeros (n : ℕ) (r : List Bool) :
    decodeAux (List.replicate n false ++ r) = (n + (decodeAux r).1, (decodeAux r).2) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, decodeAux, ih, Nat.add_right_comm]

private theorem decodeAux_block (n : ℕ) (r : List Bool) (hr : (decodeAux r).1 = 0) :
    decodeAux (true :: (List.replicate n false ++ r)) = (0, 2 * n :: (decodeAux r).2) := by
  simp [decodeAux, decodeAux_zeros, hr]

private theorem decodeAux_ones (n : ℕ) (r : List Bool) (hr : (decodeAux r).1 = 0) :
    decodeAux (List.replicate n true ++ r) = (0, List.replicate n 0 ++ (decodeAux r).2) := by
  induction n with
  | zero => exact Prod.ext hr rfl
  | succ n ih => simp [List.replicate_succ, decodeAux, ih]

private theorem decodeAux_code (L : List ℕ) : decodeAux (code L) = (0, dbl L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [code, decodeAux_block a (code L) (by rw [ih]), ih]
    rfl

private theorem exists_code (u : List Bool) :
    ∃ n L, u = List.replicate n false ++ code L := by
  induction u with
  | nil => exact ⟨0, [], rfl⟩
  | cons b u ih =>
    obtain ⟨n, L, rfl⟩ := ih
    cases b with
    | false => exact ⟨n + 1, L, rfl⟩
    | true => exact ⟨0, n :: L, rfl⟩

private theorem stackOf_of (r : List Bool) (hr : (decodeAux r).1 = 0) :
    stackOf r = (decodeAux r).2 := by
  match r, hr with
  | [], _ => rfl
  | true :: _, _ => rfl
  | false :: _, h => simp [decodeAux] at h

private theorem J_append (x y : List Bool) (hy : y.count false % 2 = 0) :
    J (x ++ y) = J x ++ J y := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have h : (b :: (x ++ y)).count false % 2 = (b :: x).count false % 2 := by
      rw [← List.cons_append, List.count_append]
      omega
    simp only [List.cons_append, J, h, ih]

private theorem J_ones (n : ℕ) : J (List.replicate n true) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, J, ih, List.count_replicate]

private theorem J_mid (u v : ℕ) :
    J (List.replicate u true ++ false :: List.replicate v true) =
      List.replicate u false ++ false :: List.replicate v true := by
  induction u with
  | zero => simp [J, J_ones, List.count_replicate]
  | succ u ih => simp [List.replicate_succ, J, ih, List.count_replicate]

private theorem J_bits_pair (v u : ℕ) (L : List ℕ) :
    J (bits (v :: u :: L)) =
      J (bits L) ++ true :: (List.replicate (u + 1) false ++ List.replicate v true) := by
  have h : J (false :: (List.replicate u true ++ false :: List.replicate v true)) =
      true :: (List.replicate (u + 1) false ++ List.replicate v true) := by
    rw [J, J_mid]
    simp [List.replicate_succ', List.count_replicate]
  rw [← h, ← J_append]
  · simp [bits]
  · simp [List.count_replicate]

private theorem bits_zeros (n : ℕ) (L : List ℕ) :
    bits (List.replicate n 0 ++ L) = bits L ++ List.replicate n false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, bits, ih, List.replicate_zero, List.append_assoc,
      ← List.replicate_succ', List.replicate_succ]

private theorem bits_bump (L : List ℕ) (hL : L ≠ []) : bits (bumpHead L) = bits L ++ [true] := by
  obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  simp [bits, bumpHead, List.replicate_succ']

private theorem dbl_zeros (n : ℕ) (L : List ℕ) :
    dbl (List.replicate n 0 ++ L) = List.replicate n 0 ++ dbl L := by
  simp [dbl]

private theorem dbl_bump (L : List ℕ) (hL : L ≠ []) :
    bumpHead (bumpHead (dbl L)) = dbl (bumpHead L) := by
  obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  simp [dbl, bumpHead, Nat.mul_add]

private theorem step_even (L R : List ℕ) (m : ℕ) :
    Step ⟨.E, L, 2 * m :: R⟩ ⟨.A, List.replicate m 0 ++ bumpHead (bumpHead L), R⟩ := by
  simp [Step, next]

private theorem step_odd (L R : List ℕ) (m : ℕ) :
    Step ⟨.E, L, (2 * m + 1) :: R⟩
      ⟨.E, List.replicate m 0 ++ bumpHead (bumpHead L), bumpHead R⟩ := by
  have h : (2 * m + 1) / 2 = m := by omega
  simp [Step, next, h]

private theorem C_half (v h : ℕ) (L R : List ℕ) :
    ReflTransGen Step ⟨.C, (2 * v + h) :: L, R⟩ ⟨.C, h :: L, List.replicate v 0 ++ R⟩ := by
  induction v generalizing R with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact .refl
  | succ v ih =>
    rw [show 2 * (v + 1) + h = 2 * v + h + 2 by omega, List.replicate_succ', List.append_assoc]
    exact .head rfl (ih (0 :: R))

private theorem carry : ∀ (L : List ℕ) (r : List Bool), (decodeAux r).1 = 0 →
    TransGen Step ⟨.C, dbl L, (decodeAux r).2⟩ (conf (J (bits L) ++ r))
  | [], r, hr => by
    refine .single ?_
    simp [Step, next, conf, bits, J, dbl, stackOf_of r hr]
  | [v], r, hr => by
    have hb : J (bits [v]) = false :: List.replicate v true := by
      simp [bits, J, J_ones, List.count_replicate]
    have h : conf (J (bits [v]) ++ r) =
        ⟨.E, [0], 1 :: (List.replicate v 0 ++ (decodeAux r).2)⟩ := by
      simp [conf, hb, stackOf, decodeAux_ones v r hr]
    rw [h]
    refine .trans_right (C_half v 0 [] _) ?_
    exact .head rfl (.head rfl (.single rfl))
  | v :: u :: L, r, hr => by
    have h₁ : (decodeAux (List.replicate v true ++ r)).1 = 0 := by
      rw [decodeAux_ones v r hr]
    let s := true :: (List.replicate (u + 1) false ++ (List.replicate v true ++ r))
    have hs : decodeAux s = (0, 2 * (u + 1) :: (List.replicate v 0 ++ (decodeAux r).2)) := by
      rw [decodeAux_block _ _ h₁, decodeAux_ones v r hr]
    have ih := carry L s (by rw [hs])
    rw [hs] at ih
    have h : J (bits (v :: u :: L)) ++ r = J (bits L) ++ s := by
      simp [J_bits_pair, s]
    rw [h]
    refine .trans_right (C_half v 0 (2 * u :: dbl L) _) ?_
    exact .head rfl (.head rfl ih)

private theorem A_nil (b : ℕ) (L : List ℕ) :
    TransGen Step ⟨.A, dbl (b :: L), []⟩ (conf (J (bits (b :: L) ++ [false]))) := by
  have h : J (bits (b :: L) ++ [false]) =
      J (bits L) ++ true :: List.replicate (b + 1) false := by
    simpa [bits] using J_bits_pair 0 b L
  have hs : decodeAux (true :: List.replicate (b + 1) false) = (0, [2 * (b + 1)]) := by
    simpa [decodeAux] using decodeAux_block (b + 1) [] rfl
  have ih := carry L (true :: List.replicate (b + 1) false) (by rw [hs])
  rw [hs] at ih
  rw [h]
  exact .head rfl (.head rfl ih)

private theorem odd_run (K M : List ℕ) (hM : M ≠ []) :
    TransGen Step ⟨.E, dbl M, bumpHead (dbl K)⟩
      (conf (J (bits M ++ code K ++ [true, false]))) := by
  induction K generalizing M with
  | nil =>
    obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hM
    have h : bits (a :: L) ++ code [] ++ [true, false] = bits ((a + 1) :: L) ++ [false] := by
      simp [bits, code, List.replicate_succ']
    have hs : Step ⟨.E, dbl (a :: L), bumpHead (dbl [])⟩ ⟨.A, dbl ((a + 1) :: L), []⟩ := by
      change Step ⟨.E, dbl (a :: L), 2 * 0 :: []⟩ ⟨.A, dbl (bumpHead (a :: L)), []⟩
      rw [← dbl_bump (a :: L) hM]
      exact step_even _ _ 0
    rw [h]
    exact .head hs (A_nil (a + 1) L)
  | cons k K ih =>
    have h : bits M ++ code (k :: K) ++ [true, false] =
        bits (List.replicate k 0 ++ bumpHead M) ++ code K ++ [true, false] := by
      simp [bits_zeros, bits_bump M hM, code]
    have hs : Step ⟨.E, dbl M, bumpHead (dbl (k :: K))⟩
        ⟨.E, dbl (List.replicate k 0 ++ bumpHead M), bumpHead (dbl K)⟩ := by
      rw [dbl_zeros, ← dbl_bump M hM]
      exact step_odd _ _ k
    have hne : List.replicate k 0 ++ bumpHead M ≠ [] := by
      cases M <;> simp [bumpHead]
    rw [h]
    exact .head hs (ih _ hne)

private theorem zeros_run (k t : ℕ) (L R : List ℕ) :
    ReflTransGen Step ⟨.A, t :: L, List.replicate (2 * k) 0 ++ R⟩ ⟨.A, (t + 4 * k) :: L, R⟩ := by
  induction k generalizing t with
  | zero => exact .refl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      show t + 4 * (k + 1) = t + 1 + 1 + 1 + 1 + 4 * k by omega,
      List.replicate_succ, List.replicate_succ]
    exact .head rfl (.head (step_even _ _ 0) (ih _))

private theorem prefix_run {q : List Bool} (hq : Blocks q) (M : List ℕ) (hM : M ≠ []) (m : ℕ)
    (r : List Bool) (hr : (decodeAux r).1 = 0) :
    ∃ P, bits P = bits M ++ true :: (List.replicate m false ++ q) ∧
      ReflTransGen Step
        ⟨.E, dbl M, (decodeAux (true :: (List.replicate m false ++ (q ++ false :: r)))).2⟩
        ⟨.A, dbl (0 :: P), (decodeAux r).2⟩ := by
  induction hq generalizing M m with
  | nil =>
    refine ⟨List.replicate m 0 ++ bumpHead M, ?_, ?_⟩
    · simp [bits_zeros, bits_bump M hM]
    · have h : List.replicate m false ++ ([] ++ false :: r) =
          List.replicate (m + 1) false ++ r := by
        simp [List.replicate_succ']
      have hs : Step ⟨.E, dbl M, 2 * (m + 1) :: (decodeAux r).2⟩
          ⟨.A, dbl (0 :: (List.replicate m 0 ++ bumpHead M)), (decodeAux r).2⟩ := by
        rw [← List.cons_append, ← List.replicate_succ, dbl_zeros, ← dbl_bump M hM]
        exact step_even _ _ (m + 1)
      rw [h, decodeAux_block _ _ hr]
      exact .single hs
  | @zero q _ ih =>
    have h : ∀ s : List Bool,
        List.replicate m false ++ false :: s = List.replicate (m + 1) false ++ s := by
      simp [List.replicate_succ']
    obtain ⟨P, hP, hs⟩ := ih M hM (m + 1)
    refine ⟨P, ?_, ?_⟩
    · rw [h]
      exact hP
    · rw [List.cons_append, h]
      exact hs
  | @one q _ ih =>
    have hne : List.replicate m 0 ++ bumpHead M ≠ [] := by
      cases M <;> simp [bumpHead]
    have hne' : bumpHead (List.replicate m 0 ++ bumpHead M) ≠ [] := by
      cases h : List.replicate m 0 ++ bumpHead M <;> simp [bumpHead]
    obtain ⟨P, hP, hs⟩ := ih _ hne' 0
    refine ⟨P, ?_, ?_⟩
    · simp [hP, bits_bump _ hne, bits_zeros, bits_bump M hM]
    · have h₁ : Step ⟨.E, dbl M,
            (decodeAux (true :: (List.replicate m false ++ (true :: true :: q ++ false :: r)))).2⟩
          ⟨.A, dbl (List.replicate m 0 ++ bumpHead M),
            (decodeAux (true :: true :: q ++ false :: r)).2⟩ := by
        rw [decodeAux_block m (true :: true :: q ++ false :: r) rfl, dbl_zeros, ← dbl_bump M hM]
        exact step_even _ _ m
      have h₂ : Step ⟨.A, dbl (List.replicate m 0 ++ bumpHead M),
            (decodeAux (true :: true :: q ++ false :: r)).2⟩
          ⟨.E, dbl (bumpHead (List.replicate m 0 ++ bumpHead M)),
            (decodeAux (true :: (q ++ false :: r))).2⟩ := by
        rw [← dbl_bump _ hne]
        rfl
      exact .head h₁ (.head h₂ hs)

theorem return_zero (u : List Bool) (hu : u = [] ∨ u.head? = some true) :
    TransGen Step (conf (false :: u)) (conf (J (false :: true :: u ++ [true, false]))) := by
  obtain ⟨n, K, rfl⟩ := exists_code u
  have hn : n = 0 := by
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ] at hu
  subst hn
  rw [List.replicate_zero, List.nil_append]
  have h : conf (false :: code K) = ⟨.E, [0], (2 * 0 + 1) :: dbl K⟩ := by
    simp [conf, stackOf, decodeAux_code]
  rw [h]
  exact .head (step_odd _ _ 0) (odd_run K [1] (by simp))

theorem return_odd (q d : List Bool) (k : ℕ) (hq : Blocks q) :
    TransGen Step
      (conf (true :: q ++ false :: List.replicate (2 * k + 1) true ++ false :: d))
      (conf (J (false :: true :: q) ++ List.replicate (2 * k + 3) true ++ d)) := by
  have hr : (decodeAux (List.replicate (2 * k + 1) true ++ false :: d)).1 = 0 := by
    simp [List.replicate_succ, decodeAux]
  obtain ⟨P, hP, hs⟩ := prefix_run hq [0] (by simp) 0 _ hr
  have hbits : bits P = false :: true :: q := by
    simpa [bits] using hP
  obtain ⟨p, P, rfl⟩ : ∃ p L, P = p :: L := by
    cases P with
    | nil => simp [bits] at hbits
    | cons p L => exact ⟨p, L, rfl⟩
  have hR : (decodeAux (List.replicate (2 * k + 1) true ++ false :: d)).2 =
      List.replicate (2 * k) 0 ++ (2 * (decodeAux d).1 + 1 + 1) :: (decodeAux d).2 := by
    rw [List.replicate_succ', List.append_assoc, decodeAux_ones]
    · rfl
    · rfl
  rw [hR] at hs
  have h₀ : conf (true :: q ++ false :: List.replicate (2 * k + 1) true ++ false :: d) =
      ⟨.E, dbl [0], (decodeAux (true :: (List.replicate 0 false ++
        (q ++ false :: (List.replicate (2 * k + 1) true ++ false :: d))))).2⟩ := by
    simp [conf, stackOf, dbl]
  rw [h₀]
  refine .trans_right hs ?_
  refine .trans_right (zeros_run k 0 _ _) ?_
  refine .head (show Step _ ⟨.C, (0 + 4 * k + 1) :: 2 * p :: dbl P,
    (2 * (decodeAux d).1 + 1) :: (decodeAux d).2⟩ from rfl) ?_
  rw [show 0 + 4 * k + 1 = 2 * (2 * k) + 1 by omega]
  refine .trans_right (C_half (2 * k) 1 _ _) ?_
  refine .head (show Step _ ⟨.E, (2 * p + 1) :: dbl P, 2 * 0 ::
    (List.replicate (2 * k) 0 ++ (2 * (decodeAux d).1 + 1) :: (decodeAux d).2)⟩ from rfl) ?_
  refine .head (step_even _ _ 0) ?_
  refine .trans_right (zeros_run k _ _ _) ?_
  have h₁ : dbl ((p + 2 * k + 2) :: P) = (2 * p + 1 + 1 + 1 + 4 * k + 1) :: dbl P := by
    simp [dbl]
    omega
  refine .head (b := ⟨.C, dbl ((p + 2 * k + 2) :: P), (decodeAux (true :: d)).2⟩) ?_ ?_
  · rw [h₁]
    rfl
  have hb : bits ((p + 2 * k + 2) :: P) = bits (p :: P) ++ List.replicate (2 * k + 2) true := by
    simp [bits, Nat.add_assoc, ← List.replicate_append_replicate]
  have h₂ : J (false :: true :: q) ++ List.replicate (2 * k + 3) true ++ d =
      J (bits ((p + 2 * k + 2) :: P)) ++ true :: d := by
    rw [hb, J_append, J_ones, hbits, List.replicate_succ' (n := 2 * k + 2)]
    · simp
    · simp [List.count_replicate]
  rw [h₂]
  exact carry _ (true :: d) rfl

private theorem norm_run (v : List Bool) (m : ℕ) :
    ReflTransGen Step (conf (true :: false :: false :: (List.replicate m true ++ v)))
      (conf (true :: false :: false ::
        (List.replicate m true ++ normTail (decide (m % 2 = 1)) v))) := by
  induction v generalizing m with
  | nil =>
    have h : normTail (decide (m % 2 = 1)) [] = [] := by
      cases decide (m % 2 = 1) <;> rfl
    rw [h]
  | cons b v ih =>
    cases b with
    | true =>
      have h : normTail (decide (m % 2 = 1)) (true :: v) =
          true :: normTail (decide ((m + 1) % 2 = 1)) v := by
        have hp : decide ((m + 1) % 2 = 1) = !decide (m % 2 = 1) := by
          rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, Nat.add_mod]
        rw [hp]
        cases decide (m % 2 = 1) <;> rfl
      have h' : ∀ s : List Bool,
          List.replicate m true ++ true :: s = List.replicate (m + 1) true ++ s := by
        simp [List.replicate_succ']
      rw [h, h', h']
      exact ih (m + 1)
    | false =>
      obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
      · have hp : decide (2 * k % 2 = 1) = false := by simp
        rw [hp]
        exact .refl
      · have hp : decide ((2 * k + 1) % 2 = 1) = true := by simp
        have hp' : decide ((2 * k + 3) % 2 = 1) = true := decide_eq_true (by omega)
        have h : ∀ s : List Bool, List.replicate (2 * k + 1) true ++ true :: true :: s =
            List.replicate (2 * k + 3) true ++ s := by
          simp [List.replicate_succ']
        have h₁ := (return_odd [false] v k (.zero .nil)).to_reflTransGen
        have e : J [false, true, false] ++ List.replicate (2 * k + 3) true ++ v =
            true :: false :: false ::
              (List.replicate (2 * k + 1) true ++ true :: true :: v) := by
          rw [h v]
          rfl
        rw [e] at h₁
        have h₂ := ih (2 * k + 3)
        rw [hp', ← h v, ← h (normTail true v)] at h₂
        rw [hp]
        exact h₁.trans h₂

theorem return_norm (v : List Bool) :
    ReflTransGen Step (conf (true :: false :: false :: v))
      (conf (N (true :: false :: false :: v))) := by
  simpa [N] using norm_run v 0

end BusyBeaver.StackLadder

end
