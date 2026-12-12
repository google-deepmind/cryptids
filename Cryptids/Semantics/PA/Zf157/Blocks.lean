/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Loops

/-!
# Blocks and the formula word inside a model of PA

The blocks are recognised by the same Boolean checks as over the natural numbers
(`ConjectureMachines.Zf157.RM`); only the register contents are now elements of the model.
-/

@[expose] public section

namespace ConjectureMachines.Zf157.Arith

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.Bootloader ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ConjectureMachines.Zf157.RM (Reg NI z157N Letter width checkLetter checkWord wsum checkPush
    checkLoad checkPopW
  checkTriMul checkUnpair checkTransfer chk)

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M

/-- The implication code of the machine: `I x y = 4 * C y x + 4`. -/
noncomputable def IA (x y : PAM M) : PAM M := 4 * CA y x + 4

omit [PAModel M] in
theorem R.to2 {s : ℕ × (Reg → PAM M)} {n n' : ℕ} {ρ ρ' : Reg → PAM M} (h : R s (n, ρ))
    (en : n = n') (e : ρ = ρ') : R s (n', ρ') := en ▸ e ▸ h

theorem push {b : ℕ} (hc : checkPush z157N b = true) (w y t l a d h : PAM M) :
    R (b, mk8 w y t l a d h 0) (b + 10, mk8 (CA t w) y 0 l a d h 0) := by
  simp only [checkPush, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  have s1 := (xfer h0 h1 (by decide) (ρ := mk8 w y t l a d h 0) (v := w) (c := 0)
    rfl rfl).to (show _ = mk8 0 y t l a d h w by mk8eq)
  have s2 := (triLoop h2 h3 h4 h5 h6 h7 (by decide) (by decide)
    (ρ := mk8 0 y t l a d h w) (t := t) (x := w) (v := 0) rfl rfl rfl).to
    (show _ = mk8 (CA t w) y 0 l a d h 0 by rw [CA_eq]; mk8eq)
  exact s1.trans s2

theorem loadA {c : ℕ} (hc : checkLoad z157N .A c = true) (w y t l a d h : PAM M) :
    R (c, mk8 w y t l a d h 0) (c + 5, mk8 w y (t + a) l a d h 0) := by
  simp only [checkLoad, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hc
  have s1 := (xfer2 h0 h1 h2 (by decide) (by decide) (by decide)
    (ρ := mk8 w y t l a d h 0) (v := a) (c2 := t) (c3 := 0) rfl rfl rfl).to
    (show _ = mk8 w y (t + a) l 0 d h a by mk8eq)
  have s2 := (xfer h3 h4 (by decide)
    (ρ := mk8 w y (t + a) l 0 d h a) (v := a) (c := 0) rfl rfl).to
    (show _ = mk8 w y (t + a) l a d h 0 by mk8eq)
  exact s1.trans s2

theorem loadD {c : ℕ} (hc : checkLoad z157N .D c = true) (w y t l a d h : PAM M) :
    R (c, mk8 w y t l a d h 0) (c + 5, mk8 w y (t + d) l a d h 0) := by
  simp only [checkLoad, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hc
  have s1 := (xfer2 h0 h1 h2 (by decide) (by decide) (by decide)
    (ρ := mk8 w y t l a d h 0) (v := d) (c2 := t) (c3 := 0) rfl rfl rfl).to
    (show _ = mk8 w y (t + d) l a 0 h d by mk8eq)
  have s2 := (xfer h3 h4 (by decide)
    (ρ := mk8 w y (t + d) l a 0 h d) (v := d) (c := 0) rfl rfl).to
    (show _ = mk8 w y (t + d) l a d h 0 by mk8eq)
  exact s1.trans s2

theorem loadH {c : ℕ} (hc : checkLoad z157N .H c = true) (w y t l a d h : PAM M) :
    R (c, mk8 w y t l a d h 0) (c + 5, mk8 w y (t + h) l a d h 0) := by
  simp only [checkLoad, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hc
  have s1 := (xfer2 h0 h1 h2 (by decide) (by decide) (by decide)
    (ρ := mk8 w y t l a d h 0) (v := h) (c2 := t) (c3 := 0) rfl rfl rfl).to
    (show _ = mk8 w y (t + h) l a d 0 h by mk8eq)
  have s2 := (xfer h3 h4 (by decide)
    (ρ := mk8 w y (t + h) l a d 0 h) (v := h) (c := 0) rfl rfl).to
    (show _ = mk8 w y (t + h) l a d h 0 by mk8eq)
  exact s1.trans s2

theorem popW {b : ℕ} (hc : checkPopW z157N b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 8, mk8 (UA w).2 0 t l a d h (UA w).1) := by
  simp only [checkPopW, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  have s1 := (walk h0 h1 h2 h3 h4 h5 (by decide) (by decide)
    (ρ := mk8 w 0 t l a d h 0) (n := w) (i := 0) (j := 0) rfl rfl rfl).to
    (show _ = mk8 0 (UA w).2 t l a d h (UA w).1 by rw [CA_zero_zero, zero_add]; mk8eq)
  have s2 := (xfer h6 h7 (by decide) (ρ := mk8 0 (UA w).2 t l a d h (UA w).1)
    (v := (UA w).2) (c := 0) rfl rfl).to
    (show _ = mk8 (UA w).2 0 t l a d h (UA w).1 by mk8eq)
  exact s1.trans s2

theorem triMul {b : ℕ} (hc : checkTriMul z157N b = true) (w t l a d h x : PAM M) :
    R (b, mk8 w 0 t l a d h x) (b + 11, mk8 w 0 (IA x t) l a d h 0) := by
  simp only [checkTriMul, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hc
  have s1 := (triLoop h0 h1 h2 h3 h4 h5 (by decide) (by decide)
    (ρ := mk8 w 0 t l a d h x) (t := t) (x := x) (v := 0) rfl rfl rfl).to
    (show _ = mk8 w (x + triA (t + x)) 0 l a d h 0 by mk8eq)
  have s2 := (mul4 h6 h7 h8 h9 h10 (ρ := mk8 w (x + triA (t + x)) 0 l a d h 0)
    (t := 0) (y := x + triA (t + x)) rfl rfl).to
    (show _ = mk8 w 0 (IA x t) l a d h 0 by
      unfold IA
      rw [CA_eq]
      mk8eq)
  exact s1.trans s2

theorem unpairA {b : ℕ} (hc : checkUnpair z157N .A b = true) (w y t l a d h : PAM M) :
    R (b, mk8 w y t l a d h 0)
      (b + 10, mk8 w 0 t ((UA (CA 0 y + l)).2) (a + (UA (CA 0 y + l)).1) d h 0) := by
  simp only [checkUnpair, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  have s1 := (walk h0 h1 h2 h3 h4 h5 (by decide) (by decide)
    (ρ := mk8 w y t l a d h 0) (n := l) (i := 0) (j := y) rfl rfl rfl).to
    (show _ = mk8 w ((UA (CA 0 y + l)).2) t 0 a d h ((UA (CA 0 y + l)).1) by mk8eq)
  have s2 := (xfer h6 h7 (by decide)
    (ρ := mk8 w ((UA (CA 0 y + l)).2) t 0 a d h ((UA (CA 0 y + l)).1))
    (v := (UA (CA 0 y + l)).2) (c := 0) rfl rfl).to
    (show _ = mk8 w 0 t ((UA (CA 0 y + l)).2) a d h ((UA (CA 0 y + l)).1) by mk8eq)
  have s3 := (xfer h8 h9 (by decide)
    (ρ := mk8 w 0 t ((UA (CA 0 y + l)).2) a d h ((UA (CA 0 y + l)).1))
    (v := (UA (CA 0 y + l)).1) (c := a) rfl rfl).to
    (show _ = mk8 w 0 t ((UA (CA 0 y + l)).2) (a + (UA (CA 0 y + l)).1) d h 0 by mk8eq)
  exact s1.trans (s2.trans s3)

theorem unpairD {b : ℕ} (hc : checkUnpair z157N .D b = true) (w y t l a d h : PAM M) :
    R (b, mk8 w y t l a d h 0)
      (b + 10, mk8 w 0 t ((UA (CA 0 y + l)).2) a (d + (UA (CA 0 y + l)).1) h 0) := by
  simp only [checkUnpair, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  have s1 := (walk h0 h1 h2 h3 h4 h5 (by decide) (by decide)
    (ρ := mk8 w y t l a d h 0) (n := l) (i := 0) (j := y) rfl rfl rfl).to
    (show _ = mk8 w ((UA (CA 0 y + l)).2) t 0 a d h ((UA (CA 0 y + l)).1) by mk8eq)
  have s2 := (xfer h6 h7 (by decide)
    (ρ := mk8 w ((UA (CA 0 y + l)).2) t 0 a d h ((UA (CA 0 y + l)).1))
    (v := (UA (CA 0 y + l)).2) (c := 0) rfl rfl).to
    (show _ = mk8 w 0 t ((UA (CA 0 y + l)).2) a d h ((UA (CA 0 y + l)).1) by mk8eq)
  have s3 := (xfer h8 h9 (by decide)
    (ρ := mk8 w 0 t ((UA (CA 0 y + l)).2) a d h ((UA (CA 0 y + l)).1))
    (v := (UA (CA 0 y + l)).1) (c := d) rfl rfl).to
    (show _ = mk8 w 0 t ((UA (CA 0 y + l)).2) a (d + (UA (CA 0 y + l)).1) h 0 by mk8eq)
  exact s1.trans (s2.trans s3)

theorem transfer {b e : ℕ} (hc : checkTransfer z157N b e = true) (w y t l a d h x : PAM M) :
    R (b, mk8 w y t l a d h x) (e, mk8 w 0 t l a 0 (h + d) (x + y)) := by
  simp only [checkTransfer, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
  have s1 := (xfer h0 h1 (by decide) (ρ := mk8 w y t l a d h x) (v := d) (c := h)
    rfl rfl).to (show _ = mk8 w y t l a 0 (h + d) x by mk8eq)
  have s2 := (xfer h2 h3 (by decide) (ρ := mk8 w y t l a 0 (h + d) x) (v := y) (c := x)
    rfl rfl).to (show _ = mk8 w 0 t l a 0 (h + d) (x + y) by mk8eq)
  exact s1.trans s2

/-! ## Letters -/

/-- Stack code over a base: `C top (code tail)`. -/
noncomputable def codeL : List (PAM M) → PAM M → PAM M
  | [], base => base
  | x :: r, base => CA x (codeL r base)

/-- Evaluation of a word on the expression stack (head = `T`), the cursor and `D`, `H`. -/
noncomputable def evalLA (a : PAM M) :
    List Letter → PAM M → PAM M → PAM M → List (PAM M) →
      Option (PAM M × PAM M × PAM M × List (PAM M))
  | [], d, h, l, s => some (d, h, l, s)
  | .a :: r, d, h, l, s => evalLA a r d h l (a :: s)
  | .d :: r, d, h, l, s => evalLA a r d h l (d :: s)
  | .h :: r, d, h, l, s => evalLA a r d h l (h :: s)
  | .P :: r, d, h, l, s => evalLA a r d h l (0 :: s)
  | .plus :: r, d, h, l, x :: s => evalLA a r d h l ((x + 1) :: s)
  | .I :: r, d, h, l, x :: y :: s => evalLA a r d h l (IA y x :: s)
  | .D :: r, d, h, l, s => evalLA a r (d + (UA l).1) h (UA l).2 s
  | .R :: r, d, h, l, s => evalLA a r 0 (h + d) l s
  | _, _, _, _, _ => none

theorem letter_a {b : ℕ} (hc : checkLetter z157N .a b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 15, mk8 (CA t w) 0 a l a d h 0) := by
  simp only [checkLetter, Bool.and_eq_true] at hc
  exact (push hc.1 w 0 t l a d h).trans
    ((loadA hc.2 (CA t w) 0 0 l a d h).to2 (by omega) (by mk8eq))

theorem letter_d {b : ℕ} (hc : checkLetter z157N .d b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 15, mk8 (CA t w) 0 d l a d h 0) := by
  simp only [checkLetter, Bool.and_eq_true] at hc
  exact (push hc.1 w 0 t l a d h).trans
    ((loadD hc.2 (CA t w) 0 0 l a d h).to2 (by omega) (by mk8eq))

theorem letter_h {b : ℕ} (hc : checkLetter z157N .h b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 15, mk8 (CA t w) 0 h l a d h 0) := by
  simp only [checkLetter, Bool.and_eq_true] at hc
  exact (push hc.1 w 0 t l a d h).trans
    ((loadH hc.2 (CA t w) 0 0 l a d h).to2 (by omega) (by mk8eq))

theorem letter_P {b : ℕ} (hc : checkLetter z157N .P b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 10, mk8 (CA t w) 0 0 l a d h 0) :=
  push hc w 0 t l a d h

theorem letter_plus {b : ℕ} (hc : checkLetter z157N .plus b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 1, mk8 w 0 (t + 1) l a d h 0) := by
  have h0 : z157N b = .inc .T (b + 1) := of_decide_eq_true hc
  exact (R.of_step (step_inc h0 (mk8 w 0 t l a d h 0))).to (by mk8eq)

theorem letter_I {b : ℕ} (hc : checkLetter z157N .I b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 19, mk8 (UA w).2 0 (IA (UA w).1 t) l a d h 0) := by
  simp only [checkLetter, Bool.and_eq_true] at hc
  exact (popW hc.1 w t l a d h).trans
    ((triMul hc.2 (UA w).2 t l a d h (UA w).1).to2 (by omega) rfl)

theorem letter_D {b : ℕ} (hc : checkLetter z157N .D b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 10, mk8 w 0 t (UA l).2 a (d + (UA l).1) h 0) := by
  have := unpairD hc w 0 t l a d h
  rw [CA_zero_zero, zero_add] at this
  exact this

theorem letter_R {b : ℕ} (hc : checkLetter z157N .R b = true) (w t l a d h : PAM M) :
    R (b, mk8 w 0 t l a d h 0) (b + 4, mk8 w 0 t l a 0 (h + d) 0) :=
  (transfer hc w 0 t l a d h 0).to (by rw [zero_add])

/-- The register program follows `evalLA` along a checked word. -/
theorem word_reach (a base : PAM M) :
    ∀ (ls : List Letter) (b : ℕ) (d h l x : PAM M) (r : List (PAM M)) (d' h' l' : PAM M)
      (s' : List (PAM M)),
      checkWord z157N ls b = true → evalLA a ls d h l (x :: r) = some (d', h', l', s') →
      b + wsum ls < z157Len →
      ∃ x' r', s' = x' :: r' ∧
        R (b, mk8 (codeL r base) 0 x l a d h 0)
          (b + wsum ls, mk8 (codeL r' base) 0 x' l' a d' h' 0) := by
  intro ls
  induction ls with
  | nil =>
    intro b d h l x r d' h' l' s' _ he hb
    simp only [evalLA, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨x, r, rfl, R.refl _ (by simpa [wsum] using hb)⟩
  | cons c ls ih =>
    intro b d h l x r d' h' l' s' hc he hb
    simp only [checkWord, Bool.and_eq_true] at hc
    obtain ⟨hcl, hcw⟩ := hc
    cases c with
    | a =>
      have e : b + wsum (Letter.a :: ls) = b + 15 + wsum ls := by simp only [wsum, width]; omega
      rw [e] at hb ⊢
      obtain ⟨x', r', hs, hr⟩ := ih (b + 15) d h l a (x :: r) d' h' l' s' hcw he hb
      exact ⟨x', r', hs, (letter_a hcl (codeL r base) x l a d h).trans hr⟩
    | d =>
      have e : b + wsum (Letter.d :: ls) = b + 15 + wsum ls := by simp only [wsum, width]; omega
      rw [e] at hb ⊢
      obtain ⟨x', r', hs, hr⟩ := ih (b + 15) d h l d (x :: r) d' h' l' s' hcw he hb
      exact ⟨x', r', hs, (letter_d hcl (codeL r base) x l a d h).trans hr⟩
    | h =>
      have e : b + wsum (Letter.h :: ls) = b + 15 + wsum ls := by simp only [wsum, width]; omega
      rw [e] at hb ⊢
      obtain ⟨x', r', hs, hr⟩ := ih (b + 15) d h l h (x :: r) d' h' l' s' hcw he hb
      exact ⟨x', r', hs, (letter_h hcl (codeL r base) x l a d h).trans hr⟩
    | P =>
      have e : b + wsum (Letter.P :: ls) = b + 10 + wsum ls := by simp only [wsum, width]; omega
      rw [e] at hb ⊢
      obtain ⟨x', r', hs, hr⟩ := ih (b + 10) d h l 0 (x :: r) d' h' l' s' hcw he hb
      exact ⟨x', r', hs, (letter_P hcl (codeL r base) x l a d h).trans hr⟩
    | plus =>
      have e : b + wsum (Letter.plus :: ls) = b + 1 + wsum ls := by
        simp only [wsum, width]; omega
      rw [e] at hb ⊢
      obtain ⟨x', r', hs, hr⟩ := ih (b + 1) d h l (x + 1) r d' h' l' s' hcw he hb
      exact ⟨x', r', hs, (letter_plus hcl (codeL r base) x l a d h).trans hr⟩
    | I =>
      cases r with
      | nil => simp [evalLA] at he
      | cons y r₂ =>
        have e : b + wsum (Letter.I :: ls) = b + 19 + wsum ls := by
          simp only [wsum, width]; omega
        rw [e] at hb ⊢
        obtain ⟨x', r', hs, hr⟩ := ih (b + 19) d h l (IA y x) r₂ d' h' l' s' hcw he hb
        refine ⟨x', r', hs, ?_⟩
        have s1 := letter_I hcl (codeL (y :: r₂) base) x l a d h
        have eU : UA (codeL (y :: r₂) base) = (y, codeL r₂ base) := UA_CA y (codeL r₂ base)
        rw [eU] at s1
        exact s1.trans hr
    | D =>
      have e : b + wsum (Letter.D :: ls) = b + 10 + wsum ls := by simp only [wsum, width]; omega
      rw [e] at hb ⊢
      obtain ⟨x', r', hs, hr⟩ :=
        ih (b + 10) (d + (UA l).1) h (UA l).2 x r d' h' l' s' hcw he hb
      exact ⟨x', r', hs, (letter_D hcl (codeL r base) x l a d h).trans hr⟩
    | R =>
      have e : b + wsum (Letter.R :: ls) = b + 4 + wsum ls := by simp only [wsum, width]; omega
      rw [e] at hb ⊢
      obtain ⟨x', r', hs, hr⟩ := ih (b + 4) 0 (h + d) l x r d' h' l' s' hcw he hb
      exact ⟨x', r', hs, (letter_R hcl (codeL r base) x l a d h).trans hr⟩

end ConjectureMachines.Zf157.Arith
