/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Codes
public import Cryptids.Semantics.PA.Zf157.Sound

/-!
# Propositional logic of the calculus of the 157-state machine

From the Łukasiewicz axiom, the zero rule and modus ponens the calculus proves the implicational
tautologies; with the quantifier axiom it proves ex falso for its constant falsum.  The
derivation of the combinators is the one of `InternalCGB2HilbertBase`, restated for the rules of
the machine.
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

open ConjectureMachines.Zf157.Arith (IA QA MA EA DA NA A16A A7A RawRules)

local notation "I" => IA
local notation "Q" => QA
local notation "F" => (DA : PAM M)

variable {P : PAM M → Prop} (r : RawRules P)
include r

/-! ## Łukasiewicz combinators -/

-- The 35-step condensed detachment derivation (`luk1 r..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
private theorem luk1 (v0 v1 v2 v3 : PAM M) (h0 : v1 ≤ v2) :
    P (I (I (I v0 v1) v2) (I
      (I v2 v0) (I v3 v0))) :=
  r.a7 v0 v2 v3 v1 h0

private theorem luk2 (v0 v1 v2 v3 v4 : PAM M) (h0 : v3 ≤ v0) :
    P (I (I (I (I v0 v1) (I v2 v1))
      (I v1 v3)) (I v4 (I v1 v3))) :=
  r.mp (luk1 r (I v1 v3) v0 (I (I v0 v1) (I v2 v1)) v4
    (le_trans (le_I_left v0 v1) (le_I_left _ _))) (luk1 r v1 v3 v0 v2 h0)

private theorem luk3 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v2 ≤ v3) :
    P (I (I (I v0 (I v1 v2)) (I
      (I v3 v1) (I v4 v1))) (I v5 (I (I v3 v1)
      (I v4 v1)))) :=
  r.mp (luk1 r (I (I v3 v1) (I v4 v1)) (I v1 v2)
    (I v0 (I v1 v2)) v5
    (le_I_right v0 (I v1 v2))) (luk2 r v3 v1 v4 v2 v0 h0)

private theorem luk4 (v0 v1 v2 v3 : PAM M) :
    P (I v0 (I (I (I v1 v2) v1)
      (I v3 v1))) :=
  r.mp (luk3 r (I v1 0) v1 v2 (I v1 v2) v3 v0 (le_I_right v1 v2))
    (luk1 r v1 0 (I v1 v2) v3 (zero_le_pam _))

private theorem luk5 (v0 v1 v2 : PAM M) :
    P (I (I (I v0 v1) v0) (I v2 v0)) :=
  r.mp (luk4 r 0 v0 v1 v2) r.zero

private theorem luk6 (v0 v1 v2 v3 : PAM M) :
    P (I (I (I v0 v1) (I v1 v2))
      (I v3 (I v1 v2))) :=
  r.mp (luk1 r (I v1 v2) v1 (I v0 v1) v3 (le_I_right v0 v1))
    (luk5 r v1 v2 v0)

private theorem luk7 (v0 v1 v2 v3 v4 : PAM M) :
    P (I (I (I v0 (I v1 v2))
      (I v3 v1)) (I v4 (I v3 v1))) :=
  r.mp (luk1 r (I v3 v1) (I v1 v2) (I v0 (I v1 v2)) v4
    (le_I_right v0 (I v1 v2))) (luk6 r v3 v1 v2 v0)

private theorem luk8 (v0 v1 v2 v3 v4 v5 : PAM M) :
    P (I (I (I v0 (I v1 v2)) (I v3
      (I v2 v4))) (I v5 (I v3 (I v2 v4)))) :=
  r.mp (luk1 r (I v3 (I v2 v4)) (I v1 v2) (I v0
    (I v1 v2)) v5
    (le_I_right v0 (I v1 v2))) (luk7 r v3 v2 v4 v1 v0)

private theorem luk9 (v0 v1 v2 v3 : PAM M) :
    P (I v0 (I (I (I v1 v2) v3)
      (I v2 v3))) :=
  r.mp (luk8 r (I v3 0) v1 v2 (I (I v1 v2) v3) v3 v0)
    (luk1 r v3 0 (I v1 v2) v2 (zero_le_pam _))

private theorem luk10 (v0 v1 v2 : PAM M) :
    P (I (I (I v0 v1) v2) (I v1 v2)) :=
  r.mp (luk9 r 0 v0 v1 v2) r.zero

private theorem luk11 (v0 v1 v2 : PAM M) :
    P (I v0 (I (I v0 v1) (I v2 v1))) :=
  r.mp (luk10 r (I v1 0) v0 (I (I v0 v1) (I v2 v1)))
    (luk1 r v1 0 v0 v2 (zero_le_pam _))

private theorem luk12 (v0 v1 v2 v3 v4 : PAM M) :
    P (I (I (I (I (I v0 v1) v2)
      (I v3 v2)) v0) (I v4 v0)) :=
  r.mp (luk1 r v0 v1 (I (I (I v0 v1) v2) (I v3 v2)) v4
    (le_trans (le_trans (le_I_right v0 v1) (le_I_left _ _)) (le_I_left _ _)))
    (luk11 r (I v0 v1) v2 v3)

private theorem luk13 (v0 v1 v2 v3 v4 v5 : PAM M) :
    P (I (I (I v0 v1) (I (I
      (I v1 v2) v3) (I v4 v3))) (I v5 (I
      (I (I v1 v2) v3) (I v4 v3)))) :=
  r.mp (luk1 r (I (I (I v1 v2) v3) (I v4 v3)) v1
    (I v0 v1) v5
    (le_I_right v0 v1)) (luk12 r v1 v2 v3 v4 v0)

private theorem luk14 (v0 v1 v2 v3 v4 v5 v6 : PAM M) :
    P (I (I (I v0 (I (I (I v1 v2) v3) (I v4 v3))) (I v5 v1)) (I v6
      (I v5 v1))) :=
  r.mp (luk1 r (I v5 v1) (I (I (I v1 v2) v3)
    (I v4 v3))
    (I v0 (I (I (I v1 v2) v3) (I v4 v3))) v6
    (le_I_right v0 (I (I (I v1 v2) v3) (I v4 v3))))
      (luk13 r v5 v1 v2 v3 v4 v0)

private theorem luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : PAM M) :
    P (I (I (I v0 (I v1 v2)) (I v3
      (I (I (I v2 v4) v5) (I v6 v5))))
      (I v7 (I v3 (I (I (I v2 v4) v5)
        (I v6 v5))))) :=
  r.mp (luk1 r (I v3 (I (I (I v2 v4) v5)
    (I v6 v5))) (I v1 v2) (I v0 (I v1 v2)) v7
    (le_I_right v0 (I v1 v2))) (luk14 r v3 v2 v4 v5 v6 v1 v0)

private theorem luk16 (v0 v1 v2 v3 v4 v5 : PAM M) :
    P (I v0 (I (I (I v1 v2)
      (I v3 v4)) (I (I (I v2 v5) v4)
      (I v3 v4)))) :=
  r.mp (luk15 r (I (I v3 v4) 0) v1 v2 (I (I v1 v2)
    (I v3 v4)) v5 v4 v3 v0)
    (luk1 r (I v3 v4) 0 (I v1 v2) (I (I v2 v5) v4)
      (zero_le_pam _))

private theorem luk17 (v0 v1 v2 v3 v4 : PAM M) :
    P (I (I (I v0 v1) (I v2 v3)) (I
      (I (I v1 v4) v3) (I v2 v3))) :=
  r.mp (luk16 r 0 v0 v1 v2 v3 v4) r.zero

private theorem luk18 (v0 v1 v2 v3 : PAM M) :
    P (I (I (I v0 v1) (I v2 v3)) (I
      (I v0 v3) (I v2 v3))) :=
  r.mp (luk17 r (I v3 0) v0 (I v0 v3) (I v2 v3) v1)
    (luk1 r v3 0 v0 v2 (zero_le_pam _))

private theorem luk19 (v0 v1 v2 v3 : PAM M) :
    P (I (I v0 (I v1 v2)) (I (I
      (I v0 v3) v2) (I v1 v2))) :=
  r.mp (luk18 r v0 v3 (I (I v0 v3) v2) (I v1 v2))
    (luk11 r (I v0 v3) v2 v1)

private theorem luk20 (v0 v1 v2 v3 v4 : PAM M) (h0 : v1 ≤ v2) :
    P (I (I (I (I (I v0 v1) v2) v3)
      (I v4 v0)) (I (I v2 v0) (I v4 v0))) :=
  r.mp (luk19 r (I (I v0 v1) v2) (I v2 v0) (I v4 v0) v3)
    (luk1 r v0 v1 v2 v4 h0)

private theorem luk21 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v3 ≤ v0) :
    P (I (I (I (I v0 v1) (I v2 v1))
      (I (I (I v1 v3) v0) v4))
      (I v5 (I (I (I v1 v3) v0) v4))) :=
  r.mp (luk1 r (I (I (I v1 v3) v0) v4) (I v2 v1)
    (I (I v0 v1) (I v2 v1)) v5
    (le_I_right (I v0 v1) (I v2 v1))) (luk20 r v1 v3 v0 v4 v2 h0)

private theorem luk22 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v3 ≤ I v4 v2) (h1 : v5 ≤ v4) :
    P (I v0 (I (I (I (I v1 v2) v3)
      (I v4 v2)) (I (I (I v2 v5) v4)
      (I v1 v2)))) :=
  r.mp (luk21 r (I v4 v2) (I v1 v2) (I (I v2 v5) v4) v3
    (I (I (I v2 v5) v4) (I v1 v2)) v0 h0)
    (luk21 r v4 v2 v1 v5 (I v1 v2) (I (I (I v1 v2) v3)
      (I v4 v2)) h1)

private theorem luk23 (v0 v1 v2 v3 v4 : PAM M) (h0 : v2 ≤ I v3 v1) (h1 : v4 ≤ v3) :
    P (I (I (I (I v0 v1) v2)
      (I v3 v1)) (I (I (I v1 v4) v3)
      (I v0 v1))) :=
  r.mp (luk22 r 0 v0 v1 v2 v3 v4 h0 h1) r.zero

private theorem luk24 (v0 v1 v2 v3 v4 : PAM M) (h0 : v4 ≤ v0) :
    P (I (I (I (I v0 v1) v2)
      (I v3 v1)) (I (I (I v1 v4) v0)
      (I v3 v1))) :=
  r.mp (luk17 r (I (I v3 v1) 0) (I v0 v1) (I
    (I v1 v4) v0) (I v3 v1) v2)
    (luk23 r v3 v1 0 v0 v4 (zero_le_pam _) h0)

private theorem luk25 (v0 v1 v2 v3 : PAM M) (h0 : v2 ≤ v3) :
    P (I (I (I (I v0 v1) v2) v3) (I
      (I v3 v1) (I v0 v1))) :=
  r.mp (luk24 r v3 (I v0 v1) (I v0 v1) (I v3 v1) v2 h0) (luk18 r v3
    (I v0 v1) v0 v1)

private theorem luk26 (v0 v1 : PAM M) : P (I v0 (I v1 v1)) :=
  r.mp (luk6 r (I v1 0) v1 v1 v0) (luk5 r v1 0 v1)

theorem rawId (a : PAM M) : P (I a a) :=
  r.mp (luk26 r 0 a) r.zero

private theorem luk28 (v0 v1 v2 : PAM M) (h0 : v1 ≤ v2) :
    P (I (I (I v0 v1) v2) (I
      (I v2 v0) v0)) :=
  r.mp (luk24 r v2 v0 v0 (I v2 v0) v1 h0) (rawId r (I
    (I v2 v0) v0))

private theorem luk29 (v0 v1 : PAM M) :
    P (I v0 (I (I v0 v1) v1)) :=
  r.mp (luk10 r (I v1 0) v0 (I (I v0 v1) v1)) (luk28 r v1 0 v0
    (zero_le_pam _))

private theorem luk30 (v0 v1 v2 : PAM M) :
    P (I (I v0 v1) (I (I
    (I v0 v2) v1) v1)) :=
  r.mp (luk18 r v0 v2 (I (I v0 v2) v1) v1) (luk29 r (I v0 v2) v1)

private theorem luk31 (v0 v1 v2 v3 : PAM M) :
    P (I (I (I (I v0 v1) v2) (I
      (I (I v0 v3) v1) v1)) (I (I (I v0 v3) v1)
      v1)) :=
  r.mp (luk30 r (I v0 v1) (I (I (I v0 v3) v1) v1) v2)
    (luk30 r v0 v1 v3)

private theorem luk32 (v0 v1 v2 v3 : PAM M) :
    P (I (I (I (I (I v0 v1) v2) v2)
      v3) (I (I v0 v2) v3)) :=
  r.mp (luk25 r (I v0 v2) v3 (I (I (I v0 v1) v2) v2)
    (I (I (I v0 v1) v2) v2) le_rfl) (luk31 r v0 v2 v3 v1)

theorem rawB (a b c : PAM M) :
    P (I (I a b) (I (I b c)
      (I a c))) :=
  r.mp (luk32 r a c b (I (I b c) (I a c))) (luk25 r a c b b le_rfl)

theorem rawPeirce (a b : PAM M) :
    P (I (I (I a b) a) a) :=
  r.mp (luk30 r a a b) (rawId r a)

theorem rawK (a b : PAM M) : P (I a (I b a)) :=
  r.mp (luk10 r (I 0 b) a (I b a)) (luk10 r 0 b a)

theorem rawComp {a b c : PAM M} (hab : P (I a b))
    (hbc : P (I b c)) : P (I a c) :=
  r.mp (r.mp (rawB r a b c) hab) hbc

theorem rawSwap (a b c : PAM M) :
    P (I (I a (I b c)) (I b
      (I a c))) :=
  rawComp r (rawB r a (I b c) c)
    (r.mp (rawB r b (I (I b c) c) (I a c)) (luk29 r b c))

theorem rawB' (a b c : PAM M) :
    P (I (I b c) (I (I a b)
      (I a c))) :=
  r.mp (rawSwap r (I a b) (I b c) (I a c)) (rawB r a b c)

theorem rawContr (a b : PAM M) :
    P (I (I a (I a b)) (I a b)) :=
  rawComp r (r.mp (rawB r (I (I a b) a) a (I a b))
    (rawPeirce r a b)) (rawPeirce r (I a b) a)

theorem rawS (a b c : PAM M) :
    P (I (I a (I b c)) (I (I a b)
      (I a c))) :=
  rawComp r
    (r.mp (rawB' r a (I b c) (I (I a b) (I a c)))
      (rawB' r a b c))
    (rawComp r (rawSwap r a (I a b) (I a c))
      (r.mp (rawB' r (I a b) (I a (I a c)) (I a c))
        (rawContr r a c)))

/-! ## The falsum -/

omit r in
/-- The negation of the machine. -/
theorem NA_def (p : PAM M) : NA p = I p F := rfl

/-- Ex falso. -/
theorem rawExplode (p : PAM M) : P (I F p) := by
  have h1 : P (I (I (Q 0 p) 0) 0) := r.mp (rawK r 0 (I (Q 0 p) 0)) r.zero
  have h2 : P (I (NA (Q 0 0)) p) := r.mp (r.a16 0 0 p) (r.gen 0 h1)
  exact rawComp r (rawK r F (Q 0 0)) h2

/-- Double negation elimination. -/
theorem rawDne (p : PAM M) : P (I (NA (NA p)) p) :=
  rawComp r (r.mp (rawB' r (NA p) F p) (rawExplode r p)) (rawPeirce r p F)

end ConjectureMachines.Semantics.PA.Zf157
