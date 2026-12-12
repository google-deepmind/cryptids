/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Frame

/-!
# What the single axiom says about the frame

The axiom of the machine has three parts: a transport of incidences between two indices that
are not apart, the invariance of an incidence along the relation of an index that holds as a
code, and a pair of hull conditions at a successor where two indices are not apart.  This file
reads the three parts in the frame of the worlds.

An incidence `Inc x y` is the failure of the atom `MA x y` for `x ≠ y`; two indices are copies,
`Cp x y`, when they are equal or the atom `EA x y` fails.
-/

@[expose] public section

noncomputable section

namespace ConjectureMachines.Semantics.PA.Zf157

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M
local notation "cI" => cIA (PAM M)
local notation "cQ" => cQA (PAM M)
local notation "cM" => cMA (PAM M)
local notation "cE" => cEA (PAM M)
local notation "cF" => cFA (PAM M)

open ConjectureMachines.Zf157.Arith (IA QA MA EA DA NA A34A VMA BA YA PA' KA GA JA RawRules)

local notation "I" => IA
local notation "Q" => QA
local notation "L" => MA
local notation "E" => EA
local notation "F" => (DA : PAM M)
local notation "N" => NA

variable {P : PAM M → Prop}

/-! ## Fresh equivalent codes -/

theorem le_sum_of_mem {a : PAM M} {l : List (PAM M)} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_add_right_pam _ _
    · exact le_trans (ih h) (by rw [add_comm]; exact le_add_right_pam _ _)

/-- A code equivalent to `p` above every member of a list. -/
theorem fresh (r : RawRules P) (p : PAM M) (l : List (PAM M)) :
    ∃ z, (∀ a ∈ l, a < z) ∧ ∀ w : World P, w.has z ↔ w.has p := by
  obtain ⟨z, hz, e⟩ := rich r p l.sum
  exact ⟨z, fun a ha => lt_of_le_of_lt (le_sum_of_mem ha) hz, e⟩

/-! ## Incidences, copies and the hull conditions -/

/-- The incidence of `x` and `y`. -/
def Inc (x y : PAM M) (w : World P) : Prop := x ≠ y ∧ ¬ w.has (L x y)

/-- `x` and `y` are copies. -/
def Cp (x y : PAM M) (w : World P) : Prop := x = y ∨ ¬ w.has (E x y)

/-- The code `i` fails. -/
def Off (i : PAM M) (w : World P) : Prop := ¬ w.has i

/-- From every `x`-successor in `p` an `x`-successor in `p` incident to `c` is reachable. -/
def HullB (x c : PAM M) (p : World P → Prop) (w : World P) : Prop :=
  ∀ t, acc x w t → p t → ∃ u, acc x t u ∧ p u ∧ Inc x c u

/-- Along `c`, incidence with `y` gives incidence with `x`. -/
def HullU (x y c : PAM M) (w : World P) : Prop :=
  ∀ t, acc c w t → Inc c y t → Inc c x t

/-- The second hull condition. -/
def HullH (x y c : PAM M) (p : World P → Prop) (w : World P) : Prop :=
  ∀ t, acc x w t → Inc x c t → ∃ u, acc y t u ∧ p u ∧
    ∀ s, acc y u s → HullU x y c s → HullB x c p s

theorem tL {x y : PAM M} (h : x ≠ y) (w : World P) : w.has (L x y) ↔ ¬ Inc x y w :=
  ⟨fun hl hi => hi.2 hl, fun hn => Classical.byContradiction fun nl => hn ⟨h, nl⟩⟩

theorem inc_irrefl (x : PAM M) (w : World P) : ¬ Inc x x w := fun h => h.1 rfl

/-! ## The three parts of the axiom -/

theorem g_parts (r : RawRules P) {a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) (w : World P) :
    w.has (VMA a d h) ∧ w.has (A34A a d h) ∧
      ¬ w.has (Q a (Q d (I (PA' a d h) (I (BA a d) (E h d))))) := by
  have hn : w.has (N (KA a d h)) := w.thm (r.g a d h had hah)
  have hg : ¬ w.has (I (A34A a d h) (I (VMA a d h)
      (Q a (Q d (I (PA' a d h) (I (BA a d) (E h d))))))) := (tN r w _).mp hn
  rw [tI r, tI r] at hg
  refine ⟨?_, ?_, fun h3 => hg fun _ _ => h3⟩
  · by_contra n
    exact hg fun _ h2 => absurd h2 n
  · by_contra n
    exact hg fun h1 _ => absurd h1 n

theorem read_B (r : RawRules P) {c x : PAM M} (cx : c ≠ x) (w : World P) :
    w.has (BA c x) ↔ HullB x c (Off c) w := by
  change w.has (Q x (I (Q x (I (I (L x c) c) c)) c)) ↔ _
  simp only [tQ r, tI r, HullB, Off]
  constructor
  · intro h t e n
    by_contra k
    refine n (h t e fun v s p => ?_)
    by_contra g
    exact k ⟨v, s, g, Ne.symm cx, fun m => g (p m)⟩
  · intro h u e g
    by_contra n
    obtain ⟨v, s, t, m⟩ := h u e n
    exact t (g v s fun hl => absurd hl m.2)

theorem read_P (r : RawRules P) {c x y : PAM M} (cx : c ≠ x) (cy : c ≠ y) (w : World P) :
    w.has (PA' c x y) ↔ HullH x y c (Off c) w := by
  change w.has (Q x (I (Q y (I (Q y (I (Q c (I (L c x) (L c y))) (BA c x))) c)) (L x c))) ↔ _
  simp only [tQ r, tI r, read_B r cx, HullH, HullU, Off]
  constructor
  · intro h t e m
    by_contra k
    refine m.2 (h t e fun v s g => ?_)
    by_contra nv
    refine k ⟨v, s, nv, fun s' rs hU => g s' rs fun i ri hx => ?_⟩
    by_contra ny
    exact (hU i ri ⟨cy, ny⟩).2 hx
  · intro h u e a
    by_contra m
    obtain ⟨v, s, n, g⟩ := h u e ⟨Ne.symm cx, m⟩
    exact n (a v s fun s' rs jb => g s' rs fun i ri hy => ⟨cx, fun hx => hy.2 (jb i ri hx)⟩)

/-- The third part: a `c`-successor and an `x`-successor of it with both hull conditions, at
which `y` and `x` are copies. -/
theorem core_witness (r : RawRules P) {c x y : PAM M} (cx : c ≠ x) (cy : c ≠ y) (w : World P) :
    ∃ v, acc c w v ∧ ∃ z, acc x v z ∧ HullB x c (Off c) z ∧ HullH x y c (Off c) z ∧
      Cp y x z ∧ ¬ v.has (Q x (E y x)) := by
  have h := (g_parts r cx cy w).2.2
  simp only [tQ r, tI r, read_P r cx cy, read_B r cx] at h
  by_contra k
  refine h fun v e z s p b => ?_
  by_contra n
  exact k ⟨v, e, z, s, b, p, .inr n, fun all => n ((tQ r _ _ v).mp all z s)⟩

/-- The second part: a code that holds stays true along its own relation, together with any
incidence that does not mention it. -/
theorem active (r : RawRules P) {i x y : PAM M} {w v : World P} (ix : i ≠ x) (iy : i ≠ y)
    (t : acc i w v) (g : w.has i) (m : Inc x y w) : v.has i ∧ Inc x y v := by
  have h : v.has (I (I i (L x y)) (Q i (I i (L x y)))) := (g_parts r ix iy v).1
  simp only [tI r, tQ r] at h
  have key : ¬ (v.has i → v.has (L x y)) := fun hv => m.2 (h hv w (acc_symm r t) g)
  exact ⟨Classical.byContradiction fun ni => key fun hi => absurd hi ni, m.1,
    fun hl => key fun _ => hl⟩

/-- A theorem label: a code `d → d`. -/
def Good (i : PAM M) : Prop := ∃ d, i = I d d

theorem good_has (r : RawRules P) {i : PAM M} (g : Good i) (w : World P) : w.has i := by
  obtain ⟨d, rfl⟩ := g
  exact w.thm (rawId r d)

theorem inc_move_active (r : RawRules P) {i x y : PAM M} {w v : World P} (ix : i ≠ x)
    (iy : i ≠ y) (t : acc i w v) (gw : w.has i) (gv : v.has i) : Inc x y w ↔ Inc x y v :=
  ⟨fun m => (active r ix iy t gw m).2, fun m => (active r ix iy (acc_symm r t) gv m).2⟩

theorem inc_move (r : RawRules P) {i x y : PAM M} {w v : World P} (ix : i ≠ x) (iy : i ≠ y)
    (t : acc i w v) (g : Good i) : Inc x y w ↔ Inc x y v :=
  inc_move_active r ix iy t (good_has r g w) (good_has r g v)

/-- With an incidence present, every index has a successor at which it is a copy of any given
index. -/
theorem copy (r : RawRules P) (x y : PAM M) {j k : PAM M} {w : World P} (m : Inc j k w) :
    ∃ v, acc y w v ∧ Cp x y v := by
  obtain ⟨c, hc, kc⟩ := fresh r (Q y (E x y)) [x, y, j, k]
  have cx : c ≠ x := ne_of_gt (hc x (by simp))
  have cy : c ≠ y := ne_of_gt (hc y (by simp))
  have cj : c ≠ j := ne_of_gt (hc j (by simp))
  have ck : c ≠ k := ne_of_gt (hc k (by simp))
  obtain ⟨v, t, _, _, _, _, _, h⟩ := core_witness r cy cx w
  by_contra bad
  refine h ((kc v).mp (active r cj ck t ((kc w).mpr ?_) m).1)
  exact (tQ r _ _ w).mpr fun u e => Classical.byContradiction fun n => bad ⟨u, e, .inr n⟩

/-- The first part: copies have the same incidences. -/
theorem transfer (r : RawRules P) {x y u : PAM M} {w : World P} (ux : u ≠ x) (uy : u ≠ y)
    (e : Cp x y w) : (Inc u x w → Inc u y w) ∧ (Inc x u w → Inc y u w) := by
  rcases e with rfl | e
  · exact ⟨id, id⟩
  have h : w.has (I (I (I (L u y) (L u x)) (I (I (L y u) (L x u)) (E x y))) (E x y)) :=
    (g_parts r uy ux w).2.1
  simp only [tI r] at h
  exact ⟨fun a => ⟨uy, fun b => e (h fun f _ => absurd (f b) a.2)⟩,
    fun a => ⟨Ne.symm uy, fun b => e (h fun _ f => absurd (f b) a.2)⟩⟩

end ConjectureMachines.Semantics.PA.Zf157
