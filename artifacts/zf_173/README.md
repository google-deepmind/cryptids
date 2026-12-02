# 173-state ZF consistency machine (`zf_173`)

This binary Turing machine has **173 states**, 345 defined transitions, and one
halting transition (`122/0`). It starts in state `0` on the blank tape. Lean
proves that it halts if and only if O'Rear's Hilbert system `ZFProvable` derives
`v₀ ∈ v₀` (`ZFInconsistent`), that it never halts, and that this equivalence is
provable in first-order Peano Arithmetic (`PAProvable`).

The machine and Lean 4 formalization were developed by H. Hernan Moraldo,
largely using Gemini 4 Neon, building directly on James Chang's 192-state
`ZF192` machine ([`jamesyc/BusyBeaver`](https://github.com/jamesyc/BusyBeaver),
commit `bd3f7575`, MIT license) and the broader ZF Turing machine lineage:
Yedidia & Aaronson (7,910), Stefan O'Rear (1,919 → 748, `zf2.nql`), Johannes
Riebel (745), Rohan Ridenour (643 → 636), Andrew Wade (588 → 393), Maxence
Faldor & Moritz Firsching ([`zf_380`](../zf_380/README.md), 380), Jeff
Ketchersid (335), Mira ([`Mira-Cult`](https://github.com/Mira-Cult) / `mira-emmy`) & Jeff Ketchersid (`m254`, 254/253), Vladimir Reshetnikov
(244/243, `K215`), Elliot Glazer (`K230`, Theory K and primitive `b ∉ a`), and
Shivam Patel (`K211`).

## Reduction from `ZF192` (`192 → 173`, and `380 → 173` vs. `zf_380`)

`zf_173` keeps `ZF192`'s leftward-shifting 7-state unary arithmetic core,
20-state register selectors, mod-3 `GO_HOME` return protocol, 9-register
3-command (`SHIFT`/`MP`/`AX`) enumerator skeleton, and contextual binary-tree
DAG decoder. It saves 19 states in three places:

- **−17 decoder states (`152 → 135`)**: replaces `ZF192`'s 8-axiom calculus with
  a 5-axiom `{→, ∀, ∉, ≠}` Hilbert system `C_NEQ + G_B2` (primitive `b ∉ a` and
  `a ≠ b`, contradiction code `2` halting on `t + h = 1` via `2 → 1`), shrinks
  the register program from 3,379 to 2,626 live sites, and merges decoder states
  via CP-SAT/LNS search.
- **−1 path state (`39 → 38`)**: removes the `cnt_1` path state.
- **−1 boot state (`1 → 0`)**: eliminates the dedicated boot state; the blank
  tape self-boots into the canonical register configuration in 7,334 steps.

The MIT-derived machine table (`machine.txt`, SHA-256
`e8e90230d6cb91fd57b8c608b6cf0fb4ff470f68c716b4a1684717e4367f64b4`) and 7
in-place generalized VM verification modules live in
[`third_party/jamesyc_busybeaver/`](../../third_party/jamesyc_busybeaver/README.google.md).
All 118 `zf_173` Lean modules under `Cryptids/` (`Cryptids/Zf173*`,
`Cryptids/Semantics/Zf173*`, `Cryptids/Semantics/PA/Zf173*`) are written from
scratch under the repository's Apache-2.0 license. Specifically,
`Cryptids/Zf173/CGB2Calc.lean` adapts `ZF192`'s `zf192.tex` Appendix A.4
proof-word compiler to `C_NEQ + G_B2`, while
`third_party/jamesyc_busybeaver/ZfThirdParty/TreeData.lean` retains `ZF192`'s
`SHIFT`/`EQ7` subtree alongside the new `zf_173` DAG data.

The constructive equiconsistency proof builds on Tarski (1965, System S₂),
Dana Scott (1955, 1974), Harvey Friedman (1973), Łukasiewicz's (1948) 35-step
condensed detachment derivation as encoded by Wernhard & Bibel (2023,
[`arXiv:2304.12827`](https://arxiv.org/abs/2304.12827)), Aczel (1988)
bisimulation, and a Foundation-free cumulative hierarchy. Compression and
synthesis draw on Re-Pair (Larsson & Moffat), ISFSM (Paull & Unger), TNF
(Brady), bbchallenge tools, OR-Tools CP-SAT, and Kissat/CaDiCaL (Armin Biere
et al.). The post-`zf_380` update and constructive + `PAProvable` verification
bar were motivated by
[`google-deepmind/cryptids#2`](https://github.com/google-deepmind/cryptids/issues/2)
(Felix Pernegger & `@winger`, alongside Elliot Glazer & Mario Carneiro's
[`ConZF`](https://github.com/digama0/ConZF)).

Parallel recent work developed around the same time includes:
- **Direct ZF (Lean 4, descending from `ZF192`):** James Chang's `ZF186`
  (Nov 30, 2026,
  [`jamesyc/BusyBeaver`](https://github.com/jamesyc/BusyBeaver/tree/main/ZF186))
  and FireflySentinel's `ZF191`/`ZF189`/`ZF187`/`ZF185` (Nov 30 – Dec 2, 2026,
  [`FireflySentinel/busy-beaver-llm-experiment`](https://github.com/FireflySentinel/busy-beaver-llm-experiment)).
- **NF-family systems (distinct from direct ZF):** R. Gutin & E. Glazer's
  184-state `NF + Cantorian Sets` machine
  [`nf-cs-bb184`](https://github.com/wlad-svennik/notes/tree/main/nf-cs-bb184)
  (Dec 2, 2026; conditional `184` bound for `ZF` assuming `Con(NF+CS)`), and
  pure Quine `NF` machines (`NF_173`, `NF_164`, and R. Gutin's `NF_161` at
  [`wlad-svennik/notes`](https://github.com/wlad-svennik/notes)), whose
  optimization write-ups were also studied during exploration (zero code or
  transitions reused).

## Review entry points

- [`third_party/jamesyc_busybeaver/`](../../third_party/jamesyc_busybeaver/README.google.md):
  MIT `LICENSE`, `METADATA`, `machine.txt`, and the 7 `ZfThirdParty/` VM files.
- [`Cryptids/Machines.lean`](../../Cryptids/Machines.lean): transition table
  `zf173` loaded from `third_party/jamesyc_busybeaver/machine.txt`.
- [`Cryptids/Zf173.lean`](../../Cryptids/Zf173.lean): `candidate_fewer_states`,
  `candidate_equivalent`, `Semantics.halts_candidate_iff_zfInconsistent`, and
  `Semantics.not_halts_candidate`.
- [`Cryptids/Semantics/Zf173.lean`](../../Cryptids/Semantics/Zf173.lean):
  constructive `CGB2Inconsistent ↔ ZFInconsistent` (`[propext, Quot.sound]`).
- [`Cryptids/Semantics/PA/Zf173.lean`](../../Cryptids/Semantics/PA/Zf173.lean):
  `paProvable_halts_zf173_iff_zfInconsistent` and
  `paProvable_halts_zf173_iff_zf380`.
- [`Cryptids/Semantics/Zf173/README.md`](../../Cryptids/Semantics/Zf173/README.md):
  proof-layer guide.

## Verification

From the repository root:

```sh
lake build
lake comparator --config comparator/zero_axioms.json
lake comparator --config comparator/zf_173_constructive.json
lake comparator --config comparator/zf_173.json
lake comparator --config comparator/pa_semantics.json
python3 verify.py
```
