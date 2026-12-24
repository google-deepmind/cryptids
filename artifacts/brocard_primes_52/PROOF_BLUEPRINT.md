# PROOF_BLUEPRINT — `brocard_primes_52` (Brocard's Conjecture (primes between squares))

## Status: proof completed (0 `sorry` in the solution module)

`ConjectureMachines.BrocardPrimes52.halts_brocardPrimes52_iff_not_brocard_primes` is proved in
`Cryptids/Semantics/BrocardPrimes52.lean` by importing `Cryptids.BrocardPrimes52Final` and closing
the statement with `simpa only [BrocardPrimesConjecture, BrocardStatement, pow_two] using
halts_iff_not_brocard`. The proof helper modules all live under `Cryptids/BrocardPrimes52*.lean`.

- `lake build Cryptids.Semantics.BrocardPrimes52` succeeds.
- `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` in the solution modules.
- `Cryptids/Challenge/BrocardPrimes52.lean` intentionally keeps its `:= by sorry` statement as the
  upstream `comparator` challenge mirror; the proof is supplied by the solution module.

## Verified facts (v3 authoritative)

- States: `52` (`0..51`), start state `0`, alphabet `{0, 1}`.
- Defined transitions: `103`; undefined (`---`) slots: `1` = `(40, 1)`.
- Unique reachable HALT slot: `(40, 1)`.
- Other undefined slots (to be proved unreachable in the semantics): none.
- Reachability: `52/52` states reachable from state 0 (BFS in `machine.txt`).
- Canonical `machine.txt` SHA-256: `122b7ea413db7d738e2466ea412f2aaab8c7965295ab368cef98afba10e8b96c`.
- Blank-tape prefix: 200,000 steps from state 0 without reaching an undefined slot (checked by `verifiers/verify_brocard_primes_52.py`).

### Corrections against the legacy package

- All SHA-256 values, state counts and transition counts were recomputed from the canonical `machine.txt`; the README is regenerated from those facts.
- The legacy Lean skeletons contained invalid imports, `sorry`, custom `axiom`s, and `True` placeholders. They are replaced by self-contained compiling files, and the semantic equivalence is now proved.

### Proof status (discharged)

1. The canonical table is registered in the upstream repo (`artifacts/.../machine.txt`, `load_machine_rows%`, comparator entry).
2. The boot/outer-loop invariants and the reachability argument for the single HALT slot are proved in `Cryptids/BrocardPrimes52Boot.lean`, `Machinery`, `Composite`, `Square`, `SquareMacros`, `Stage`, and `Walk`.
3. `Halts machine blank ↔ ¬ BrocardPrimesConjecture` is proved with no `sorry` and only the permitted axioms (`Cryptids/BrocardPrimes52Final.lean` + `Cryptids/Semantics/BrocardPrimes52.lean`).
4. `#print axioms` and `lake build Cryptids.Semantics.BrocardPrimes52` were run; the remaining package-level `lake build` / `verify.py` / comparator checks are documented in `HANDOFF_STATUS.md`.

---

## Retained legacy blueprint (proof-strategy sketch)

> The text below is the original package's proof plan. Where it disagrees with the verified facts above, the facts above win.

# Lean 4 Proof Blueprint: `brocard_primes_52` (Brocard's Conjecture (Primes between Squares))

- **World Record**: **BB(52)** (beats BB(72), -20 states (-27.8%))
- **Active Instructions (`BBi`)**: `103`
- **Canonical `machine.txt` Format**: `52` rows (`0..51`), start state = `0`, zero `#` comments (ready for `load_machine_rows%`)
- **SHA-256 (`machine.txt`)**: `122b7ea413db7d738e2466ea412f2aaab8c7965295ab368cef98afba10e8b96c`
- **Reachability**: `52/52` states reachable from state `0`
- **Undefined / HALT Slots (from BFS)**: `[(40, 1)]`
- **Blank-Tape Sanity (from state `0`)**: `200,000` steps, `0` halts, `0` undefined transitions, `99/103` active slots exercised

## 1. Mathematical Statement & Invariant
- **Equivalence**: Halts iff for some k >= 2 there are fewer than 4 primes strictly between p_k^2 and p_{k+1}^2.
- **Tape & Control Invariant**: Uses the Square-Exit Primality Theorem: scans n upward testing primality via Core12, tracks a 4-prime countdown inside each (p_k^2, p_{k+1}^2) interval without multiplication, and halts iff a square p_{k+1}^2 is reached with countdown > 0.

## 2. Exact `Core12` Isomorphism (24/24 Verified)
This machine embeds `Cryptids.Core12` **verbatim** (all 23 internal transitions + `L(0) = 1L A` match identically; only `J(0)` exits to the outer controller):
- **State Map (verified from `Cryptids/BrocardPrimes52Machinery.lean`)**: `M=2 G=3 H=4 I=5 L=6 F=7 B=8 A=49 K=9 N=10 D=1 E=11`
- **Entry State (`Core12.B`)**: `8` (called from outer slots `[(22, 0), (29, 0)]`)
- **Exit State (`Core12.K`)**: `9`, where reading `0` steps left to state `12`; the outer controller then distinguishes prime (`12` reading `0`) from composite (`12` reading `1`).
- **Lean 4 Reuse Strategy**: `Cryptids/BrocardPrimes52Machinery.lean` instantiates `Cryptids.Core12.Core M` using the exact 12-state index map above, discharging the primality-testing lemmas (`core_prime` and `core_composite`) without re-proving trial division.

## 3. Recommended Lean 4 Proof Structure (`0 sorry`, `0 custom axioms`)
1. `Cryptids/Machines.lean`: register `def BrocardPrimes52 : Machine 52 := load_machine_rows% "artifacts/brocard_primes_52/machine.txt"`.
2. `Cryptids/BrocardPrimes52.lean`:
   - `def core : Core BrocardPrimes52` using `[49, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]` and exit `12` (proved by `decide` / `rfl` on the 24 finite transition equalities).
   - `theorem boot`: blank tape from state `0` reaches the initial outer checkpoint in finite explicit steps (proved via bounded symbolic execution / `decide` or `step_n`).
   - `Outer` macro-step lemmas: prove each outer scan/update loop (only `40` outer states) preserves the tape invariant and calls `core` on the exact next candidate.
   - `theorem round_step` / `round_halt`: connect `Core12` prime/composite exit at state `12` to either advancing the counter or reaching unique HALT `(40, 1)`.
   - `theorem halts_BrocardPrimes52_iff`: prove `Halts BrocardPrimes52 ↔ ¬ Conjecture` by well-founded / step-progress induction (same pattern as `Legendre20.lean` / `Oppermann21.lean`).
3. `Cryptids/Semantics/BrocardPrimes52.lean`: connect the machine-level predicate to the standard Mathlib/Nat number-theoretic statement and audit `#print axioms` (only `propext`, `Classical.choice`, `Quot.sound`).

## 4. Complete `0..51` Transition Table & 200k-Step Hit Profile
| State | Role | Read 0 | Hit0 (200k) | Read 1 | Hit1 (200k) |
|---:|---|---|---:|---|---:|
| `0` | START (Outer) | `1L43` | 1 | `1R51` | 1 |
| `1` | Core12.B | `0L1` | 0 | `0L11` | 496 |
| `2` | Core12.C | `0R3` | 4847 | `1L8` | 488 |
| `3` | Core12.D | `1R3` | 43459 | `0R4` | 4846 |
| `4` | Core12.E | `1R5` | 4846 | `1R4` | 34283 |
| `5` | Core12.F | `0L49` | 495 | `0L6` | 4351 |
| `6` | Core12.G | `1L7` | 4351 | `1L6` | 34285 |
| `7` | Core12.H | `1R2` | 4351 | `0L7` | 38258 |
| `8` | Core12.I | `0R2` | 984 | `0L8` | 4139 |
| `9` | Core12.J | `1L12` | 34 | `1R1` | 461 |
| `10` | Core12.K | `0L8` | 496 | `0L10` | 5422 |
| `11` | Core12.L | `1L49` | 0 | `1L10` | 496 |
| `12` | Core12 Exit | `0R13` | 10 | `0R23` | 24 |
| `13` | Outer | `0R14` | 10 | `1R13` | 202 |
| `14` | Outer | `0R15` | 10 | `1R14` | 54 |
| `15` | Outer | `0R16` | 11 | `1R15` | 24 |
| `16` | Outer | `0L17` | 11 | `1R16` | 32 |
| `17` | Outer | `1L19` | 2 | `0L18` | 10 |
| `18` | Outer | `0R17` | 1 | `1L19` | 9 |
| `19` | Outer | `0L20` | 11 | `1L19` | 16 |
| `20` | Outer | `1L21` | 11 | `1L20` | 22 |
| `21` | Outer | `1R34` | 21 | `0L22` | 10 |
| `22` | Outer | `0L1` | 10 | `1L22` | 44 |
| `23` | Outer | `0R24` | 25 | `1R23` | 353 |
| `24` | Outer | `1R30` | 5 | `1R25` | 20 |
| `25` | Outer | `1L26` | 20 | `1R25` | 71 |
| `26` | Outer | `0R36` | 2 | `0L27` | 20 |
| `27` | Outer | `0L28` | 25 | `1L27` | 111 |
| `28` | Outer | `1R29` | 25 | `1L28` | 376 |
| `29` | Outer | `0L1` | 25 | `1R29` | 376 |
| `30` | Outer | `1R45` | 4 | `0L31` | 22 |
| `31` | Outer | `0L32` | 22 | `1L31` | 89 |
| `32` | Outer | `0L33` | 22 | `1L32` | 431 |
| `33` | Outer | `0R26` | 2 | `0R21` | 20 |
| `34` | Outer | `0R35` | 21 | `1R34` | 398 |
| `35` | Outer | `1R30` | 21 | `1R35` | 87 |
| `36` | Outer | `0R37` | 2 | `1R36` | 34 |
| `37` | Outer | `1R38` | 2 | `1R37` | 6 |
| `38` | Outer | `1R39` | 2 | `1R38` | 6 |
| `39` | Outer | `0L27` | 5 | `0R40` | 3 |
| `40` | Outer | `0R41` | 3 | `---` | 0 |
| `41` | Outer | `1R42` | 2 | `1L42` | 1 |
| `42` | Outer | `1R43` | 3 | `1L0` | 0 |
| `43` | Outer | `1R44` | 3 | `1R44` | 1 |
| `44` | Outer | `1R45` | 2 | `1R50` | 2 |
| `45` | Outer | `1L48` | 6 | `0R46` | 2 |
| `46` | Outer | `0R45` | 0 | `0R47` | 2 |
| `47` | Outer | `1R45` | 2 | `1R47` | 2 |
| `48` | Outer | `0L39` | 6 | `1L48` | 20 |
| `49` | Core12.A | `1L9` | 495 | `1L49` | 4844 |
| `50` | Outer | `1L15` | 1 | `0R0` | 1 |
| `51` | Outer | `0R23` | 1 | `1R51` | 3 |
