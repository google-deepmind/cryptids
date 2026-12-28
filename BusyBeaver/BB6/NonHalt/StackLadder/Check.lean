module

public import BusyBeaver.BB6.NonHalt.StackLadder.Defs
import Mathlib.Tactic.Common

@[expose] public section

namespace BusyBeaver.StackLadder

inductive Cert where
  | leaf (first width gaps : ℕ)
  | node (pivot : ℕ) (l r : Cert)

noncomputable def scan (k width mask fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ next cur gaps =>
      Bool.rec (motive := fun _ => Bool)
        (next (Nat.add cur (Nat.land gaps mask)) (Nat.shiftRight gaps width))
        true (Nat.beq cur k))
    fuel

noncomputable def walk (P : ℕ → Bool) (width mask fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ next cur gaps =>
      Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool)
          (next (Nat.add cur (Nat.land gaps mask)) (Nat.shiftRight gaps width))
          true (Nat.beq gaps 0))
        (P cur))
    fuel

theorem of_walk {P : ℕ → Bool} {k width mask : ℕ} :
    ∀ (fuel cur gaps : ℕ), walk P width mask fuel cur gaps = true →
      scan k width mask fuel cur gaps = true → P k = true := by
  intro fuel
  induction fuel with
  | zero => intro cur gaps h _; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro cur gaps hw hs
    change Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool)
        (walk P width mask n (Nat.add cur (Nat.land gaps mask)) (Nat.shiftRight gaps width))
        true (Nat.beq gaps 0))
      (P cur) = true at hw
    change Bool.rec (motive := fun _ => Bool)
      (scan k width mask n (Nat.add cur (Nat.land gaps mask)) (Nat.shiftRight gaps width))
      true (Nat.beq cur k) = true at hs
    cases hP : P cur
    · rw [hP] at hw
      exact absurd hw Bool.false_ne_true
    · rw [hP] at hw
      cases hk : Nat.beq cur k
      · rw [hk] at hs
        cases hg : Nat.beq gaps 0
        · rw [hg] at hw
          exact ih _ _ hw hs
        · have h0 : gaps = 0 := Nat.eq_of_beq_eq_true hg
          subst h0
          have hstay : ∀ m, scan k width mask m cur 0 = false := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm =>
              change Bool.rec (motive := fun _ => Bool)
                (scan k width mask m (Nat.add cur (Nat.land 0 mask)) (Nat.shiftRight 0 width))
                true (Nat.beq cur k) = false
              have z1 : Nat.add cur (Nat.land 0 mask) = cur := by
                change cur + (0 &&& mask) = cur
                rw [Nat.zero_and, Nat.add_zero]
              have z2 : Nat.shiftRight 0 width = 0 := Nat.zero_shiftRight _
              rw [z1, z2, hk]
              exact ihm
          have z1 : Nat.add cur (Nat.land 0 mask) = cur := by
            change cur + (0 &&& mask) = cur
            rw [Nat.zero_and, Nat.add_zero]
          have z2 : Nat.shiftRight 0 width = 0 := Nat.zero_shiftRight _
          rw [z1, z2, hstay] at hs
          exact absurd hs Bool.false_ne_true
      · obtain rfl := Nat.eq_of_beq_eq_true hk
        exact hP

noncomputable def Cert.has (k : ℕ) (C : Cert) : Bool :=
  Cert.rec (motive := fun _ => Bool)
    (fun first width gaps =>
      scan k width (Nat.sub (Nat.shiftLeft 1 width) 1) 64 first gaps)
    (fun p _ _ hl hr => Bool.rec (motive := fun _ => Bool) hl hr (Nat.ble p k)) C

noncomputable def Cert.all (P : ℕ → Bool) (C : Cert) : Bool :=
  Cert.rec (motive := fun _ => Bool)
    (fun first width gaps =>
      walk P width (Nat.sub (Nat.shiftLeft 1 width) 1) 64 first gaps)
    (fun _ _ _ hl hr => hl && hr) C

theorem Cert.all_node {P : ℕ → Bool} {p : ℕ} {l r : Cert} (hl : l.all P = true)
    (hr : r.all P = true) : (Cert.node p l r).all P = true :=
  (Bool.and_eq_true _ _).symm ▸ ⟨hl, hr⟩

theorem Cert.of_all {P : ℕ → Bool} {k : ℕ} {C : Cert} (hC : C.all P = true)
    (h : C.has k = true) : P k = true := by
  induction C with
  | leaf first width gaps =>
    change walk P width (Nat.sub (Nat.shiftLeft 1 width) 1) 64 first gaps = true at hC
    change scan k width (Nat.sub (Nat.shiftLeft 1 width) 1) 64 first gaps = true at h
    exact of_walk _ _ _ hC h
  | node p l r ihl ihr =>
    change (l.all P && r.all P) = true at hC
    change Bool.rec (motive := fun _ => Bool) (l.has k) (r.has k) (Nat.ble p k) = true at h
    rw [Bool.and_eq_true] at hC
    cases hb : Nat.ble p k <;> rw [hb] at h
    · exact ihl hC.1 h
    · exact ihr hC.2 h

def put (E : Dfa) (t : ℕ × ℕ) (c : Bool) : ℕ × ℕ :=
  match t.2 with
  | 0 => (E.step t.1 c, 0)
  | 1 => cond c (E.step t.1 true, 2) (E.step t.1 false, 0)
  | 2 => cond c (E.step t.1 true, 1) (E.step (E.step t.1 true) true, 2)
  | 3 => cond c (t.1, 4) (E.step t.1 false, 1)
  | _ => t

def final (E : Dfa) (t : ℕ × ℕ) : Bool :=
  E.good t.1 && Nat.ble t.2 2

def code (p ph : ℕ) (t : ℕ × ℕ) : ℕ :=
  ((ph + 4 * t.2) * 32768 + p) * 32768 + t.1

noncomputable def mem (C : Cert) (p ph : ℕ) (t : ℕ × ℕ) : Bool :=
  Nat.blt p 32768 && Nat.blt t.1 32768 && Nat.blt t.2 4 && C.has (code p ph t)

noncomputable def go (dead : ℕ) (C : Cert) (p ph : ℕ) (t : ℕ × ℕ) : Bool :=
  Nat.beq p dead || mem C p ph t

noncomputable def decode (step : ℕ → ℕ → ℕ → ℕ → Bool) (e : ℕ) : Bool :=
  step (Nat.land (Nat.shiftRight e 15) 32767) (Nat.land (Nat.shiftRight e 30) 3)
    (Nat.land e 32767) (Nat.shiftRight e 32)

theorem decode_eq (step : ℕ → ℕ → ℕ → ℕ → Bool) (e : ℕ) :
    decode step e = step (e / 32768 % 32768) (e / 1073741824 % 4) (e % 32768)
      (e / 4294967296) := by
  have e1 : Nat.land (Nat.shiftRight e 15) 32767 = e / 32768 % 32768 := by
    change (e >>> 15) &&& (2 ^ 15 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have e2 : Nat.land (Nat.shiftRight e 30) 3 = e / 1073741824 % 4 := by
    change (e >>> 30) &&& (2 ^ 2 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have e3 : Nat.land e 32767 = e % 32768 := by
    change e &&& (2 ^ 15 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have e4 : Nat.shiftRight e 32 = e / 4294967296 := Nat.shiftRight_eq_div_pow _ _
  simp only [decode, e1, e2, e3, e4]

theorem of_mem {fast : ℕ → ℕ → ℕ → ℕ → Bool} {step : ℕ → ℕ → ℕ × ℕ → Bool}
    (hf : ∀ p ph j h, fast p ph j h = true → step p ph (j, h) = true)
    {C : Cert}
    (hC : C.all (decode fast) = true) {p ph : ℕ} {t : ℕ × ℕ} (hph : ph < 4)
    (h : mem C p ph t = true) : step p ph t = true := by
  simp only [mem, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  rw [Nat.blt_eq] at h0 h1 h2
  have h4 := Cert.of_all hC h3
  have e1 : code p ph t / 32768 % 32768 = p := by unfold code; omega
  have e2 : code p ph t / 1073741824 % 4 = ph := by unfold code; omega
  have e3 : code p ph t % 32768 = t.1 := by unfold code; omega
  have e4 : code p ph t / 4294967296 = t.2 := by unfold code; omega
  rw [decode_eq, e1, e2, e3, e4] at h4
  exact hf p ph t.1 t.2 h4

def Dead (D : Dfa) (dead : ℕ) : Prop :=
  ∀ w : List Bool, D.good (w.foldl D.step dead) = false

theorem dead_of {D : Dfa} {dead : ℕ} (hf : D.step dead false = dead)
    (ht : D.step dead true = dead) (hg : D.good dead = false) : Dead D dead := by
  intro w
  have h : w.foldl D.step dead = dead := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      have hc : D.step dead c = dead := by cases c <;> assumption
      rw [List.foldl_cons, hc, ih]
  rw [h, hg]

theorem of_go {D : Dfa} {dead : ℕ} (hd : Dead D dead) {C : Cert} {p ph : ℕ} {t : ℕ × ℕ}
    {w : List Bool} (hw : D.good (w.foldl D.step p) = true) (h : go dead C p ph t = true) :
    mem C p ph t = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain rfl := Nat.eq_of_beq_eq_true h
    rw [hd w] at hw
    exact absurd hw Bool.false_ne_true
  · exact h

noncomputable def getFast (t : Tree) : ℕ → ℕ :=
  Tree.rec (motive := fun _ => ℕ → ℕ) (fun n _ => n)
    (fun _ _ fl fr i => Nat.casesOn (motive := fun _ => ℕ) (Nat.shiftRight i 1)
      (Bool.rec (motive := fun _ => ℕ) (fr 0) (fl 0) (Nat.beq (Nat.land i 1) 0))
      (fun h => Bool.rec (motive := fun _ => ℕ) (fr (Nat.succ h)) (fl (Nat.succ h))
        (Nat.beq (Nat.land i 1) 0))) t

theorem getFast_eq (t : Tree) : ∀ i, getFast t i = t.get i := by
  induction t with
  | leaf n => intro i; rfl
  | node l r ihl ihr =>
    intro i
    have h : getFast (.node l r) i =
        cond (Nat.beq (i &&& 1) 0) (getFast l (i >>> 1)) (getFast r (i >>> 1)) := by
      change Nat.casesOn (motive := fun _ => ℕ) (i >>> 1)
        (Bool.rec (motive := fun _ => ℕ) (getFast r 0) (getFast l 0) (Nat.beq (i &&& 1) 0))
        (fun h => Bool.rec (motive := fun _ => ℕ) (getFast r (h + 1)) (getFast l (h + 1))
          (Nat.beq (i &&& 1) 0)) = _
      cases i >>> 1 <;> cases Nat.beq (i &&& 1) 0 <;> rfl
    rw [h, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ihl, ihr, Tree.get]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> rfl

noncomputable def entryFast (D : Dfa) (s : ℕ) : ℕ :=
  Nat.shiftRight (getFast D.table (Nat.shiftRight s 3)) (Nat.mul 32 (Nat.land s 7))

theorem entry_eq (D : Dfa) (s : ℕ) : D.entry s = entryFast D s % 4294967296 := by
  have e1 : Nat.shiftRight s 3 = s / 8 := Nat.shiftRight_eq_div_pow _ _
  have e2 : Nat.land s 7 = s % 8 := by
    change s &&& (2 ^ 3 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [entryFast, getFast_eq, e1, e2]
  rfl

noncomputable def stepOf (e : ℕ) (b : Bool) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.land e 32767) (Nat.land (Nat.shiftRight e 15) 32767) b

noncomputable def goodOf (e : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight e 30) 1) 1

noncomputable def stepFast (D : Dfa) (s : ℕ) (b : Bool) : ℕ :=
  stepOf (entryFast D s) b

theorem stepFast_eq (D : Dfa) (s : ℕ) (b : Bool) : stepFast D s b = D.step s b := by
  have h : ∀ x : ℕ, Nat.land x 32767 = x % 32768 := by
    intro x
    change x &&& (2 ^ 15 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have h' : ∀ x : ℕ, Nat.shiftRight x 15 = x / 32768 := fun x => Nat.shiftRight_eq_div_pow _ _
  cases b
  · change Nat.land (entryFast D s) 32767 = D.entry s % 32768
    rw [h, entry_eq]
    omega
  · change Nat.land (Nat.shiftRight (entryFast D s) 15) 32767 = D.entry s / 32768 % 32768
    rw [h, h', entry_eq]
    omega

noncomputable def goodFast (D : Dfa) (s : ℕ) : Bool :=
  goodOf (entryFast D s)

theorem goodFast_eq (D : Dfa) (s : ℕ) : goodFast D s = D.good s := by
  have e : Nat.shiftRight (entryFast D s) 30 = entryFast D s / 2 ^ 30 :=
    Nat.shiftRight_eq_div_pow _ _
  change Nat.beq ((Nat.shiftRight (entryFast D s) 30) &&& 1) 1 = (D.entry s).testBit 30
  rw [e, Nat.and_one_is_mod, entry_eq, show (4294967296 : ℕ) = 2 ^ 32 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (entryFast D s / 2 ^ 30) with h | h <;> rw [h] <;> rfl

noncomputable def putOf (E : Dfa) (ee h : ℕ) (c : Bool) (k : ℕ → ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) (k (stepOf ee false) 1) false c)
          (Nat.beq h 3))
        (Bool.rec (motive := fun _ => Bool)
          (k (stepFast E (stepOf ee true) true) 2)
          (k (stepOf ee true) 1) c)
        (Nat.beq h 2))
      (Bool.rec (motive := fun _ => Bool)
        (k (stepOf ee false) 0)
        (k (stepOf ee true) 2) c)
      (Nat.beq h 1))
    (k (stepOf ee c) 0)
    (Nat.beq h 0)

noncomputable def putFast (E : Dfa) (j h : ℕ) (c : Bool) (k : ℕ → ℕ → Bool) : Bool :=
  putOf E (entryFast E j) h c k

theorem step_lt (D : Dfa) (s : ℕ) (b : Bool) : D.step s b < 32768 := by
  unfold Dfa.step
  split <;> omega

theorem stepOf_eq (D : Dfa) (s : ℕ) (b : Bool) : stepOf (entryFast D s) b = D.step s b :=
  stepFast_eq D s b

theorem goodOf_eq (D : Dfa) (s : ℕ) : goodOf (entryFast D s) = D.good s :=
  goodFast_eq D s

def Put (E : Dfa) (t : ℕ × ℕ) (c : Bool) (k : ℕ → ℕ → Bool) : Prop :=
  (put E t c).1 < 32768 ∧ (put E t c).2 < 4 ∧ k (put E t c).1 (put E t c).2 = true

theorem of_putOf {E : Dfa} {j h : ℕ} {c : Bool} {k : ℕ → ℕ → Bool}
    (hp : putOf E (entryFast E j) h c k = true) : Put E (j, h) c k := by
  have e : ∀ b, stepOf (entryFast E j) b = E.step j b := stepOf_eq E j
  unfold putOf at hp
  simp only [stepFast_eq, e] at hp
  unfold Put
  match h, hp with
  | 0, hp =>
    change E.step j c < 32768 ∧ 0 < 4 ∧ k (E.step j c) 0 = true
    exact ⟨step_lt _ _ _, by omega, hp⟩
  | 1, hp =>
    cases c
    · change E.step j false < 32768 ∧ 0 < 4 ∧ k (E.step j false) 0 = true
      exact ⟨step_lt _ _ _, by omega, hp⟩
    · change E.step j true < 32768 ∧ 2 < 4 ∧ k (E.step j true) 2 = true
      exact ⟨step_lt _ _ _, by omega, hp⟩
  | 2, hp =>
    cases c
    · change E.step (E.step j true) true < 32768 ∧ 2 < 4 ∧ k (E.step (E.step j true) true) 2 = true
      exact ⟨step_lt _ _ _, by omega, hp⟩
    · change E.step j true < 32768 ∧ 1 < 4 ∧ k (E.step j true) 1 = true
      exact ⟨step_lt _ _ _, by omega, hp⟩
  | 3, hp =>
    cases c
    · change E.step j false < 32768 ∧ 1 < 4 ∧ k (E.step j false) 1 = true
      exact ⟨step_lt _ _ _, by omega, hp⟩
    · exact absurd hp Bool.false_ne_true
  | _ + 4, hp => exact absurd hp Bool.false_ne_true

noncomputable def goFast (dead : ℕ) (C : Cert) (p ph j h : ℕ) : Bool :=
  Nat.beq p dead ||
    C.has (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add ph (Nat.mul 4 h)) 32768) p) 32768) j)

theorem of_goFast {dead : ℕ} {C : Cert} {p ph j h : ℕ} (hp : p < 32768) (hj : j < 32768)
    (hh : h < 4) (hg : goFast dead C p ph j h = true) : go dead C p ph (j, h) = true := by
  have h0 : Nat.blt p 32768 = true := by rw [Nat.blt_eq]; exact hp
  have h1 : Nat.blt j 32768 = true := by rw [Nat.blt_eq]; exact hj
  have h2 : Nat.blt h 4 = true := by rw [Nat.blt_eq]; exact hh
  unfold goFast at hg
  unfold go mem
  rw [h0, h1, h2]
  exact hg

def par (w : List Bool) : Bool :=
  decide (w.count false % 2 = 0)

theorem par_cons (c : Bool) (w : List Bool) : par (c :: w) = cond c (par w) (!par w) := by
  cases c
  · rcases Nat.mod_two_eq_zero_or_one (w.count false) with h | h <;>
      simp [par, Nat.add_mod, h]
  · simp [par]

theorem J_cons (c : Bool) (w : List Bool) : J (c :: w) = par (c :: w) :: J w :=
  rfl

def bit (b : Bool) : ℕ :=
  cond b 1 0

theorem bit_lt (b : Bool) : bit b < 4 := by
  cases b <;> decide

theorem foldl_put_copy (E : Dfa) (w : List Bool) (j : ℕ) :
    w.foldl (put E) (j, 0) = (w.foldl E.step j, 0) := by
  induction w generalizing j with
  | nil => rfl
  | cons c w ih => exact ih _

noncomputable def go3 (same : Bool) (dead : ℕ) (C : Cert) (p : ℕ) (t : ℕ × ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (go dead C p 3 t) true
    (same && Nat.beq t.2 0 && Nat.beq p t.1)

noncomputable def goFast3 (same : Bool) (dead : ℕ) (C : Cert) (p j h : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (goFast dead C p 3 j h) true
    (same && Nat.beq h 0 && Nat.beq p j)

theorem of_goFast3 {same : Bool} {dead : ℕ} {C : Cert} {p j h : ℕ} (hp : p < 32768)
    (hj : j < 32768) (hh : h < 4) (hg : goFast3 same dead C p j h = true) :
    go3 same dead C p (j, h) = true := by
  unfold goFast3 at hg
  unfold go3
  change Bool.rec (motive := fun _ => Bool) (go dead C p 3 (j, h)) true
    (same && Nat.beq h 0 && Nat.beq p j) = true
  cases hc : same && Nat.beq h 0 && Nat.beq p j
  · rw [hc] at hg
    exact of_goFast hp hj hh hg
  · rfl

noncomputable def stepX (D E : Dfa) (dead : ℕ) (C : Cert) (p ph : ℕ) (t : ℕ × ℕ) : Bool :=
  (Nat.beq ph 1 || !D.good p || final E (put E (put E t false) false)) &&
    go dead C (D.step p false) (bit (!Nat.beq ph 1)) (put E t (Nat.beq ph 1)) &&
    go dead C (D.step p true) (bit (Nat.beq ph 1)) (put E t (Nat.beq ph 1))

theorem of_put1 {E : Dfa} {dead : ℕ} {C : Cert} {q ph j h : ℕ} {c : Bool}
    (hq : q < 32768) (hp : putOf E (entryFast E j) h c (fun a b => goFast dead C q ph a b) = true) :
    go dead C q ph (put E (j, h) c) = true := by
  obtain ⟨h1, h2, h3⟩ := of_putOf hp
  exact of_goFast hq h1 h2 h3

theorem of_put2 {E : Dfa} {dead : ℕ} {C : Cert} {q ph j h : ℕ} {c c' : Bool}
    (hq : q < 32768) (hp : putOf E (entryFast E j) h c
      (fun a b => putFast E a b c' fun x y => goFast dead C q ph x y) = true) :
    go dead C q ph (put E (put E (j, h) c) c') = true := by
  obtain ⟨_, _, h3⟩ := of_putOf hp
  obtain ⟨h4, h5, h6⟩ := of_putOf h3
  exact of_goFast hq h4 h5 h6

theorem of_put13 {E : Dfa} {same : Bool} {dead : ℕ} {C : Cert} {q j h : ℕ} {c : Bool}
    (hq : q < 32768)
    (hp : putOf E (entryFast E j) h c (fun a b => goFast3 same dead C q a b) = true) :
    go3 same dead C q (put E (j, h) c) = true := by
  obtain ⟨h1, h2, h3⟩ := of_putOf hp
  exact of_goFast3 hq h1 h2 h3

theorem of_put23 {E : Dfa} {same : Bool} {dead : ℕ} {C : Cert} {q j h : ℕ} {c c' : Bool}
    (hq : q < 32768) (hp : putOf E (entryFast E j) h c
      (fun a b => putFast E a b c' fun x y => goFast3 same dead C q x y) = true) :
    go3 same dead C q (put E (put E (j, h) c) c') = true := by
  obtain ⟨_, _, h3⟩ := of_putOf hp
  obtain ⟨h4, h5, h6⟩ := of_putOf h3
  exact of_goFast3 hq h4 h5 h6

noncomputable def fastX (D E : Dfa) (dead : ℕ) (C : Cert) (p ph j h : ℕ) : Bool :=
  (Nat.beq ph 1 || !goodOf (entryFast D p) ||
    putOf E (entryFast E j) h false fun a b => putFast E a b false fun x y =>
      goodFast E x && Nat.ble y 2) &&
  (putOf E (entryFast E j) h (Nat.beq ph 1) fun a b =>
    goFast dead C (stepOf (entryFast D p) false) (bit (!Nat.beq ph 1)) a b) &&
  (putOf E (entryFast E j) h (Nat.beq ph 1) fun a b =>
    goFast dead C (stepOf (entryFast D p) true) (bit (Nat.beq ph 1)) a b)

theorem of_fastX (D E : Dfa) (dead : ℕ) (C : Cert) (p ph j h : ℕ)
    (hf : fastX D E dead C p ph j h = true) : stepX D E dead C p ph (j, h) = true := by
  simp only [fastX, stepOf_eq, goodOf_eq, Bool.and_eq_true] at hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  simp only [stepX, Bool.and_eq_true]
  refine ⟨⟨?_, of_put1 (step_lt _ _ _) h2⟩, of_put1 (step_lt _ _ _) h3⟩
  rcases (Bool.or_eq_true _ _).mp h1 with h1 | h1
  · rw [h1, Bool.true_or]
  · obtain ⟨g1, _, g3⟩ := of_putOf h1
    obtain ⟨g4, _, g6⟩ := of_putOf g3
    simp only [goodFast_eq] at g6
    exact (Bool.or_eq_true _ _).mpr (Or.inr g6)

theorem run_X {D E : Dfa} {dead : ℕ} {C : Cert} (hd : Dead D dead)
    (hC : C.all (decode (fastX D E dead C)) = true) (u : List Bool) :
    ∀ (p : ℕ) (t : ℕ × ℕ), D.good (u.foldl D.step p) = true →
      mem C p (bit (par (u ++ [true, false]))) t = true →
      final E ((J (u ++ [true, false])).foldl (put E) t) = true := by
  induction u with
  | nil =>
    intro p t hg hm
    have hs := of_mem (of_fastX D E dead C) hC (bit_lt _) hm
    have h0 : bit (par ([] ++ [true, false])) = 0 := by decide
    have hJ : J ([] ++ [true, false]) = [false, false] := by decide
    have hp : D.good p = true := hg
    rw [h0] at hs
    simp only [stepX, Bool.and_eq_true] at hs
    have h1 := hs.1.1
    rw [hp, show Nat.beq 0 1 = false from rfl] at h1
    rw [hJ]
    exact h1
  | cons c u ih =>
    intro p t hg hm
    have hs := of_mem (of_fastX D E dead C) hC (bit_lt _) hm
    simp only [stepX, Bool.and_eq_true] at hs
    have hb : ∀ b, Nat.beq (bit b) 1 = b := by decide
    have hpar : par (c :: u ++ [true, false]) =
        cond c (par (u ++ [true, false])) (!par (u ++ [true, false])) :=
      par_cons _ _
    have hJ : J (c :: u ++ [true, false]) =
        par (c :: u ++ [true, false]) :: J (u ++ [true, false]) := rfl
    rw [hJ, List.foldl_cons]
    rw [hb] at hs
    rw [hpar] at hs ⊢
    rw [List.foldl_cons] at hg
    refine ih (D.step p c) _ hg (of_go hd hg ?_)
    cases c
    · simpa using hs.1.2
    · simpa using hs.2

noncomputable def stepY (D E : Dfa) (same : Bool) (dead : ℕ) (C : Cert) (p ph : ℕ)
    (t : ℕ × ℕ) : Bool :=
  cond (Nat.beq ph 2)
    (go dead C (D.step (D.step p true) true) 2 (put E (put E t true) true) &&
      go3 same dead C (D.step p false) (put E t true))
    (cond (Nat.beq ph 3)
      ((!D.good p || final E t) &&
        go3 same dead C (D.step p false) (put E t false) &&
        go3 same dead C (D.step p true) (put E t true))
      (go dead C (D.step p false) (bit (!Nat.beq ph 1)) (put E t (Nat.beq ph 1)) &&
        go dead C (D.step (D.step p true) true) (bit (Nat.beq ph 1))
          (put E (put E t (Nat.beq ph 1)) (Nat.beq ph 1)) &&
        (!Nat.beq ph 1 ||
          go dead C (D.step (D.step p false) true) 2 (put E (put E t true) true))))

noncomputable def fastY (D E : Dfa) (same : Bool) (dead : ℕ) (C : Cert) (p ph j h : ℕ) : Bool :=
  cond (Nat.beq ph 3)
    ((!goodOf (entryFast D p) || (goodOf (entryFast E j) && Nat.ble h 2)) &&
      (putOf E (entryFast E j) h false fun a b =>
        goFast3 same dead C (stepOf (entryFast D p) false) a b) &&
      (putOf E (entryFast E j) h true fun a b =>
        goFast3 same dead C (stepOf (entryFast D p) true) a b))
    (cond (Nat.beq ph 2)
      ((putOf E (entryFast E j) h true fun a b => putFast E a b true fun x y =>
          goFast dead C (stepFast D (stepOf (entryFast D p) true) true) 2 x y) &&
        (putOf E (entryFast E j) h true fun a b =>
          goFast3 same dead C (stepOf (entryFast D p) false) a b))
      ((putOf E (entryFast E j) h (Nat.beq ph 1) fun a b =>
          goFast dead C (stepOf (entryFast D p) false) (bit (!Nat.beq ph 1)) a b) &&
        (putOf E (entryFast E j) h (Nat.beq ph 1) fun a b =>
          putFast E a b (Nat.beq ph 1) fun x y =>
            goFast dead C (stepFast D (stepOf (entryFast D p) true) true)
              (bit (Nat.beq ph 1)) x y) &&
        (!Nat.beq ph 1 ||
          putOf E (entryFast E j) h true fun a b => putFast E a b true fun x y =>
            goFast dead C (stepFast D (stepOf (entryFast D p) false) true) 2 x y)))

theorem of_fastY (D E : Dfa) (same : Bool) (dead : ℕ) (C : Cert) (p ph j h : ℕ)
    (hf : fastY D E same dead C p ph j h = true) :
    stepY D E same dead C p ph (j, h) = true := by
  simp only [fastY, stepOf_eq, goodOf_eq, stepFast_eq] at hf
  unfold stepY
  cases h2 : Nat.beq ph 2
  · cases h3 : Nat.beq ph 3
    · rw [h2, h3] at hf
      simp only [Bool.cond_false, Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨g1, g2⟩, g3⟩ := hf
      refine ⟨⟨of_put1 (step_lt _ _ _) g1, of_put2 (step_lt _ _ _) g2⟩, ?_⟩
      rcases (Bool.or_eq_true _ _).mp g3 with g3 | g3
      · rw [g3, Bool.true_or]
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (of_put2 (step_lt _ _ _) g3))
    · rw [h3] at hf
      simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨g1, g2⟩, g3⟩ := hf
      exact ⟨⟨g1, of_put13 (step_lt _ _ _) g2⟩, of_put13 (step_lt _ _ _) g3⟩
  · have h3 : Nat.beq ph 3 = false := by rw [Nat.eq_of_beq_eq_true h2]; rfl
    rw [h2, h3] at hf
    simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at hf ⊢
    exact ⟨of_put2 (step_lt _ _ _) hf.1, of_put13 (step_lt _ _ _) hf.2⟩

theorem run_Y3 {D E : Dfa} {same : Bool} {dead : ℕ} {C : Cert} (hd : Dead D dead)
    (hs : same = true → D = E) (hC : C.all (decode (fastY D E same dead C)) = true)
    (d : List Bool) :
    ∀ (p : ℕ) (t : ℕ × ℕ), D.good (d.foldl D.step p) = true → go3 same dead C p t = true →
      final E (d.foldl (put E) t) = true := by
  induction d with
  | nil =>
    intro p t hg hm
    unfold go3 at hm
    cases hc : same && Nat.beq t.2 0 && Nat.beq p t.1
    · rw [hc] at hm
      have h := of_mem (of_fastY D E same dead C) hC (by decide) (of_go hd hg hm)
      have hp : D.good p = true := hg
      simp only [stepY, show Nat.beq 3 2 = false from rfl, show Nat.beq 3 3 = true from rfl,
        Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at h
      have h1 := h.1.1
      rw [hp] at h1
      exact h1
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain rfl := hs h1
      have h4 : t = (p, 0) := Prod.ext (Nat.eq_of_beq_eq_true h3).symm (Nat.eq_of_beq_eq_true h2)
      subst h4
      change (D.good p && Nat.ble 0 2) = true
      rw [show D.good p = true from hg]
      rfl
  | cons c d ih =>
    intro p t hg hm
    unfold go3 at hm
    cases hc : same && Nat.beq t.2 0 && Nat.beq p t.1
    · rw [hc] at hm
      have h := of_mem (of_fastY D E same dead C) hC (by decide) (of_go hd hg hm)
      simp only [stepY, show Nat.beq 3 2 = false from rfl, show Nat.beq 3 3 = true from rfl,
        Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at h
      rw [List.foldl_cons] at hg ⊢
      refine ih (D.step p c) _ hg ?_
      cases c
      · exact h.1.2
      · exact h.2
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain rfl := hs h1
      have h4 : t = (p, 0) := Prod.ext (Nat.eq_of_beq_eq_true h3).symm (Nat.eq_of_beq_eq_true h2)
      subst h4
      rw [foldl_put_copy]
      change (D.good ((c :: d).foldl D.step p) && Nat.ble 0 2) = true
      rw [hg]
      rfl

theorem run_Y2 {D E : Dfa} {same : Bool} {dead : ℕ} {C : Cert} (hd : Dead D dead)
    (hsame : same = true → D = E)
    (hC : C.all (decode (fastY D E same dead C)) = true) (d : List Bool) (k : ℕ) :
    ∀ (p : ℕ) (t : ℕ × ℕ),
      D.good ((List.replicate (2 * k) true ++ false :: d).foldl D.step p) = true →
      mem C p 2 t = true →
      final E ((List.replicate (2 * k + 1) true ++ d).foldl (put E) t) = true := by
  induction k with
  | zero =>
    intro p t hg hm
    have hs := of_mem (of_fastY D E same dead C) hC (by decide) hm
    simp only [stepY, show Nat.beq 2 2 = true from rfl, Bool.cond_true, Bool.and_eq_true] at hs
    exact run_Y3 hd hsame hC d (D.step p false) _ hg hs.2
  | succ k ih =>
    intro p t hg hm
    have hs := of_mem (of_fastY D E same dead C) hC (by decide) hm
    simp only [stepY, show Nat.beq 2 2 = true from rfl, Bool.cond_true, Bool.and_eq_true] at hs
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have e' : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by omega
    rw [e, List.replicate_succ, List.replicate_succ] at hg
    rw [e', List.replicate_succ (n := 2 * k + 1 + 1), List.replicate_succ (n := 2 * k + 1)]
    exact ih (D.step (D.step p true) true) _ hg (of_go hd hg hs.1)

theorem run_Y1 {D E : Dfa} {same : Bool} {dead : ℕ} {C : Cert} (hd : Dead D dead)
    (hsame : same = true → D = E)
    (hC : C.all (decode (fastY D E same dead C)) = true) (d : List Bool) (k : ℕ) {q : List Bool}
    (hq : Blocks q) :
    ∀ (p : ℕ) (t : ℕ × ℕ),
      D.good ((q ++ false :: (List.replicate (2 * k + 1) true ++ false :: d)).foldl D.step p)
        = true →
      mem C p (bit (par q)) t = true →
      final E ((J q ++ (List.replicate (2 * k + 3) true ++ d)).foldl (put E) t) = true := by
  have hb : ∀ b, Nat.beq (bit b) 1 = b := by decide
  have h2 : ∀ b, Nat.beq (bit b) 2 = false := by decide
  have h3 : ∀ b, Nat.beq (bit b) 3 = false := by decide
  induction hq with
  | nil =>
    intro p t hg hm
    have hs := of_mem (of_fastY D E same dead C) hC (bit_lt _) hm
    have h0 : par [] = true := by decide
    rw [h0] at hs
    simp only [stepY, h2, h3, hb, Bool.cond_false, Bool.and_eq_true] at hs
    have e : 2 * k + 3 = 2 * k + 1 + 1 + 1 := by omega
    have hg' : D.good ((List.replicate (2 * k) true ++ false :: d).foldl D.step
        (D.step (D.step p false) true)) = true := by
      rw [List.replicate_succ] at hg
      exact hg
    rw [e, List.replicate_succ (n := 2 * k + 1 + 1), List.replicate_succ (n := 2 * k + 1)]
    exact run_Y2 hd hsame hC d k _ _ hg' (of_go hd hg' hs.2)
  | @zero q _ ih =>
    intro p t hg hm
    have hs := of_mem (of_fastY D E same dead C) hC (bit_lt _) hm
    have hpar : par (false :: q) = !par q := par_cons _ _
    simp only [stepY, h2, h3, hb, Bool.cond_false, Bool.and_eq_true] at hs
    have h1 := hs.1.1
    rw [hpar, Bool.not_not] at h1
    rw [J_cons, hpar]
    exact ih (D.step p false) _ hg (of_go hd hg h1)
  | @one q _ ih =>
    intro p t hg hm
    have hs := of_mem (of_fastY D E same dead C) hC (bit_lt _) hm
    have hpar1 : par (true :: q) = par q := par_cons _ _
    have hpar : par (true :: true :: q) = par q := by rw [par_cons, Bool.cond_true, hpar1]
    simp only [stepY, h2, h3, hb, Bool.cond_false, Bool.and_eq_true] at hs
    have h1 := hs.1.2
    rw [hpar] at h1
    rw [J_cons, J_cons, hpar, hpar1]
    exact ih (D.step (D.step p true) true) _ hg (of_go hd hg h1)

noncomputable def stepS (D : Dfa) (S : Cert) (e : ℕ) : Bool :=
  !goodFast D e && !goodFast D (stepFast D e true) &&
    S.has (stepFast D e false) && S.has (stepFast D (stepFast D e true) true)

theorem run_S {D : Dfa} {S : Cert} (hS : S.all (stepS D S) = true) :
    ∀ (n : ℕ) (w : List Bool) (s : ℕ), w.length = n → S.has s = true →
      D.good (w.foldl D.step s) = true → ∃ q d, Blocks q ∧ w = q ++ true :: false :: d := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w s hn hs hg
    have h := Cert.of_all hS hs
    simp only [stepS, goodFast_eq, stepFast_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    match w with
    | [] => exact absurd (h0.symm.trans hg) Bool.false_ne_true
    | [true] => exact absurd (h1.symm.trans hg) Bool.false_ne_true
    | false :: w =>
      obtain ⟨q, d, hq, rfl⟩ :=
        ih w.length (by simp only [List.length_cons] at hn; omega) w _ rfl h2 hg
      exact ⟨false :: q, d, .zero hq, rfl⟩
    | true :: true :: w =>
      obtain ⟨q, d, hq, rfl⟩ :=
        ih w.length (by simp only [List.length_cons] at hn; omega) w _ rfl h3 hg
      exact ⟨true :: true :: q, d, .one hq, rfl⟩
    | true :: false :: d => exact ⟨[], d, .nil, rfl⟩

end BusyBeaver.StackLadder

end
