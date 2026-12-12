# 157-state ZF consistency machine (`zf_157`)

This binary Turing machine has **157 states**, 313 defined transitions, and one
halting transition (`100/0`). It starts in state `0` on the blank tape. Lean
proves that first-order Peano Arithmetic proves "the machine halts if and only
if `ZF` is inconsistent" (`PAProvable`), hence that it halts if and only if
O'Rear's Hilbert system `ZFProvable` derives `v₀ ∈ v₀` (`ZFInconsistent`),
that it never halts, and that it halts if and only if
[`zf_173`](../zf_173/README.md) halts.

The machine and its Lean proofs were obtained by Alex Gu with an internal agent
harness using GPT-6.3-Astra and Claude Fable 5.2.

## The machine

`zf_157` is the 159-state machine of the research note
[*Ordinary ZF and the 159-state Busy Beaver bound*](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/zf159-20261210)
(10 December 2026, AI model attribution GPT-6.3-Astra; a written reduction with
finite checks) with two states removed:

- **−1 selector state.** One state of the register-selector dispatch is
  dropped. The register program is unchanged, and the blank tape reaches the
  same first frame after 42,714 steps instead of 42,726.
- **−1 decoder state.** The block `aR` of the register program (push the top
  of the expression stack, load `A`, move `D` into `H`) is used both at the
  head of the axiom command and at its two successful exits. At the head it
  saves the quantified formula and adds the old `D` to `H`, so that the same
  piece `DdI` runs twice in a row; at the exits `A = 0`, and the block saves
  the top of the stack and hands the conclusion to the halting test.

The table descends from James Chang's MIT-licensed `ZF192`
([`jamesyc/BusyBeaver`](https://github.com/jamesyc/BusyBeaver)) and is kept in
[`third_party/jamesyc_busybeaver/zf_157/machine.txt`](../../third_party/jamesyc_busybeaver/zf_157/machine.txt)
(SHA-256 `6019f156e33302e039816cec67b4a14d9257bb4e00567097454953a4d45a575e`).

## How it works

The tape holds eight unary registers `W, Y, T, L, A, D, H, X` to the left of a
48-cell instruction window; the leftward-shifting arithmetic core and the
register selectors are those of `ZfThirdParty`'s `LeftShiftArithHW`. After
42,714 steps the blank tape is the first clean frame: state `87`, head `-8`,
`H = 2`, all other registers `0`.

The register program enumerates the theorems of a numeric proof calculus.
With `C` the Cantor pairing, a formula is a number:
`x → y = 4 · C(y, x) + 4`, `Q_i x = (x → i) + 1`, `M(x, y) = (x → y) + 2`,
`E(x, y) = (x → y) + 3`, falsum `2`. The theorems are `0`, the instances of a
quantifier axiom `A16`, of Łukasiewicz's axiom `A7` and of one set-theoretic
axiom `G`, closed under modus ponens and generalization
(`RawRules` in [`Sound.lean`](../../Cryptids/Semantics/PA/Zf157/Sound.lean)).
`W` is a stack of theorems over a bottom marker, `T` and `H` hold two more,
and the cursor `L` is read as a sequence of three commands: shift (`SH`),
detach (`MP`) and instantiate the axioms (`AX`). The machine halts when the
theorem `1` appears. When the stack is exhausted the marker `e` is replaced
by `e + 1` and a new cursor is built from it; every script of commands is
eventually run.

## What Lean proves

In an arbitrary model `M` of first-order `PA`
([`Cryptids/Semantics/PA/Zf157.lean`](../../Cryptids/Semantics/PA/Zf157.lean),
`Zf157.mHalts_zf157_iff_mZfInconsistent`):

1. **Tape to registers** ([`Cryptids/Zf157/Core/`](../../Cryptids/Zf157/Core/),
   [`ArithPhys.lean`](../../Cryptids/Semantics/PA/Zf157/ArithPhys.lean)): the
   boot run and all 2,273 instruction windows are checked against the table,
   and the machine halts in `M` iff the register machine halts from the first
   clean frame.
2. **Halting gives a derivation** ([`Sound.lean`](../../Cryptids/Semantics/PA/Zf157/Sound.lean),
   `sound`): if the run halts, `1` belongs to every definable set closed under
   the rules of the calculus.
3. **A derivation gives halting** ([`Compile.lean`](../../Cryptids/Semantics/PA/Zf157/Compile.lean),
   [`Complete.lean`](../../Cryptids/Semantics/PA/Zf157/Complete.lean),
   `mHalts_of_rules`): the set of formulas that some script of commands
   produces above every stack is definable and closed under the rules, and the
   renewals reach every script.
4. **The calculus and `C_NEQ + G_B2`**: under a translation of codes the rules
   of the machine preserve provability in the calculus `C_NEQ + G_B2` of
   `zf_173` ([`RawSound.lean`](../../Cryptids/Semantics/PA/Zf157/RawSound.lean),
   `mzfInconsistent_of_rules`); conversely every theorem of `C_NEQ + G_B2`
   translates to a theorem of the machine under the mark of a world of its
   canonical frame ([`Embed.lean`](../../Cryptids/Semantics/PA/Zf157/Embed.lean),
   `rules_of_mzfInconsistent`). `Zf173.Link4` identifies the inconsistency of
   `C_NEQ + G_B2` inside `M` with `MZFInconsistent M`.

By completeness of first-order logic this gives
`paProvable_halts_zf157_iff_zfInconsistent` and
`paProvable_halts_zf157_iff_zf173`. The instance in the standard model
([`Cryptids/Zf157.lean`](../../Cryptids/Zf157.lean)) gives
`Semantics.halts_candidate_iff_zfInconsistent`, `Semantics.not_halts_candidate`
and `candidate_equivalent`.

All of these use `propext`, `Classical.choice` and `Quot.sound`;
`candidate_fewer_states` uses no axioms.

## Verification

`python3 verify.py` checks the table against `Cryptids/Machines.lean` and
`Challenge.lean`, simulates the machine on the blank tape and checks the first
clean frame at step 42,714 (state `87`, head `-8`, 146 ones).
