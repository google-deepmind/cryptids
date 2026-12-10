# BB(6) Mixed-Radix Bi-Stack Machine (`1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`)

This note gives a self-contained mathematical formulation and a kernel-verified Lean 4 equivalence proof for the undecided 6-state, 2-symbol Busy Beaver holdout

```text
1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD
```

- **Formal equivalence proof:** [`M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD.lean`](../../BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD.lean)
- **Focused comparator check:** [`comparator/mixed_radix_bistack.json`](../../comparator/mixed_radix_bistack.json)
- **Wiki status check:** At the time of writing, no page or mention of `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD` (or its 48 `1RB`/`1LB` symmetry variants) appears on [`wiki.bbchallenge.org`](https://wiki.bbchallenge.org/).

---

## Transition Table

| State | Read `0` | Read `1` |
| :---: | :---: | :---: |
| `A` | `1RB` | `1LE` |
| `B` | `0RC` | `0RB` |
| `C` | `1RD` | `1RF` |
| `D` | `1LA` | `0LE` |
| `E` | `0LD` | `0LB` |
| `F` | `---` (Halt) | `0RD` |

The machine starts in state `A` on an all-`0` tape and halts if and only if it reaches the undefined `(F, 0)` transition.

---

## Equivalent Mathematical Problem

### 1. Complete Exact Two-Stack Bit System

A configuration consists of a direction $d \in \{\to, \leftarrow\}$ (corresponding to TM states `B` and `D`) together with two eventually-zero infinite binary strings $L, R \in \{0, 1\}^{\omega}$, each read **outward** from the active boundary (closest-to-head bit first).

Starting from the blank tape, after 1 raw Turing machine step the configuration is

$$
(\to,\; \mathtt{1}\mathtt{0}^{\infty},\; \mathtt{0}^{\infty}).
$$

From any configuration, apply the unique matching prefix-rewrite rule below (where $x \in \{\mathtt{0}, \mathtt{1}\}$ denotes an arbitrary bit):

**Mode $\to$ (match the prefix of $R$):**

| Input | Output | Raw TM Steps |
| :--- | :--- | :---: |
| $(\to,\; L,\; \mathtt{1}\,r)$ | $(\to,\; \mathtt{0}\,L,\; r)$ | 1 |
| $(\to,\; L,\; \mathtt{00}x\,r)$ | $(\leftarrow,\; L,\; \mathtt{011}\,r)$ | 5 ($x=\mathtt{0}$) / 9 ($x=\mathtt{1}$) |
| $(\to,\; L,\; \mathtt{010}\,r)$ | **Halt** | 2 (enters `(F, 0)`) |
| $(\to,\; L,\; \mathtt{0110}\,r)$ | $(\to,\; \mathtt{0110}\,L,\; r)$ | 6 |
| $(\to,\; L,\; \mathtt{0111}\,r)$ | $(\leftarrow,\; L,\; \mathtt{0000}\,r)$ | 7 |

**Mode $\leftarrow$ (match the prefix of $L$, and the first bit of $R$ when noted):**

| Input | Output | Raw TM Steps |
| :--- | :--- | :---: |
| $(\leftarrow,\; \mathtt{00}\,l,\; R)$ | $(\to,\; \mathtt{01}\,l,\; R)$ | 3 |
| $(\leftarrow,\; \mathtt{010}\,l,\; R)$ | $(\leftarrow,\; l,\; \mathtt{011}\,R)$ | 3 |
| $(\leftarrow,\; \mathtt{0110}\,l,\; R)$ | $(\leftarrow,\; l,\; \mathtt{0111}\,R)$ | 12 |
| $(\leftarrow,\; \mathtt{0111}\,l,\; \mathtt{0}\,r)$ | $(\to,\; \mathtt{1100}\,l,\; \mathtt{1}\,r)$ | 9 |
| $(\leftarrow,\; \mathtt{0111}\,l,\; \mathtt{1}\,r)$ | $(\leftarrow,\; \mathtt{100}\,l,\; \mathtt{00}\,r)$ | 9 |
| $(\leftarrow,\; \mathtt{10}\,l,\; R)$ | $(\leftarrow,\; l,\; \mathtt{00}\,R)$ | 2 |
| $(\leftarrow,\; \mathtt{110}\,l,\; R)$ | $(\leftarrow,\; l,\; \mathtt{011}\,R)$ | 7 |
| $(\leftarrow,\; \mathtt{111}\,l,\; x\,r)$ | $(\leftarrow,\; \mathtt{0}\,l,\; \mathtt{011}\,r)$ | 8 ($x=\mathtt{0}$) / 12 ($x=\mathtt{1}$) |

**Problem.** Starting from $(\to,\; \mathtt{1}\mathtt{0}^{\infty},\; \mathtt{0}^{\infty})$, does iterating these 13 rules ever reach **Halt**?

Both prefix sets — $\{\mathtt{1}, \mathtt{000}, \mathtt{001}, \mathtt{010}, \mathtt{0110}, \mathtt{0111}\}$ on $R$ and $\{\mathtt{00}, \mathtt{010}, \mathtt{0110}, \mathtt{0111}, \mathtt{10}, \mathtt{110}, \mathtt{111}\}$ on $L$ — are complete prefix-free partitions of $\{0, 1\}^{\omega}$, and no intermediate step of any rule visits `(F, 0)` except the explicit halting rule $(\to, L, \mathtt{010}\,r)$. Thus this bit-stack system halts if and only if `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD` halts on the blank tape.

---

### 2. Mixed-Radix Bi-Stack Structure

Grouping the bit strings into fixed-width words reveals a coupled base-2 / shifted balanced-base-3 stack machine:

- **Left stack $L$** (closest-to-head first): binary digits $0_2 = \mathtt{010110}$ and $1_2 = \mathtt{000110}$, packed LSB-first into $m$-bit blocks $\mathrm{bin}(m, v)$ ($0 \le v < 2^m$), interleaved with base-3 division gates $D_3 = \mathtt{0110}$ ($\div 3^k$).
- **Right stack $R$** (closest-to-head first): doubling gates $M = \mathtt{011011}$ ($\times 2^k$), interleaved with shifted balanced-ternary digits $T_0 = \mathtt{0111}$, $T_1 = \mathtt{0000}$, $T_2 = \mathtt{0110}$ (encoding $\{-1, 0, +1\} + 1$), packed LSB-first into $d$-trit blocks $\mathrm{tern}(d, x)$ ($0 \le x < 3^d$). The infinite blank tail $\mathtt{0}^{\infty}$ is $T_1^{\infty}$, representing balanced-ternary $0$.

Composing 1–2 rules from Section 1 yields seven unconditional macro gate laws:

| Macro Input | Macro Output | Raw TM Steps | Arithmetic Meaning |
| :--- | :--- | :---: | :--- |
| $(\to,\; L,\; T_0\,r)$ | $(\leftarrow,\; L,\; T_1\,r)$ | 7 | Increment trit $0 \to 1$, bounce left |
| $(\to,\; L,\; T_1\,r)$ | $(\leftarrow,\; L,\; T_2\,r)$ | 5 | Increment blank trit $1 \to 2$, bounce left |
| $(\to,\; L,\; T_2\,r)$ | $(\to,\; D_3\,L,\; r)$ | 6 | Overflow trit $2 \to 0$, push $\div 3$ gate left, carry right |
| $(\to,\; L,\; M\,r)$ | $(\to,\; 1_2\,L,\; r)$ | 8 | Double carry across $\times 2$, push binary $1$ left |
| $(\leftarrow,\; 1_2\,l,\; R)$ | $(\to,\; 0_2\,l,\; R)$ | 3 | Decrement binary $1 \to 0$, emit $+1$ carry right |
| $(\leftarrow,\; 0_2\,l,\; R)$ | $(\leftarrow,\; l,\; M\,R)$ | 10 | Borrow from binary $0$, restore $\times 2$ gate right |
| $(\leftarrow,\; D_3\,l,\; R)$ | $(\leftarrow,\; l,\; T_0\,R)$ | 12 | Reset $\div 3$ gate back to trit $0$ on right |

Iterating these seven laws compresses full aligned sweeps into big-step mixed-radix arithmetic (implemented directly by the Lean transition map `next`):

1. **Leftward drain ($\leftarrow$):** Draining a prefix of $\mathrm{bin}(m, v)$ and $\div 3^k$ blocks from $L$ evaluates the mixed-radix composition

$$
M \mapsto 2^m M + v \qquad \text{and} \qquad M \mapsto \left\lfloor \frac{M}{3^k} \right\rfloor,
$$

converting each $\mathrm{bin}(m, v)$ into a $\times 2^m$ gate and each $\div 3^k$ gate into the base-3 remainder $M \bmod 3^k$ on $R$, then injecting the resulting carry $M$ rightward.

2. **Rightward carry ($\to$):** Injecting a carry $c$ into $R$ doubles across $\times 2^m$ gates ($c \mapsto 2^m c$) and carry-adds into base-3 blocks:

$$
x \mapsto (x + c) \bmod 3^d, \qquad c \mapsto \left\lfloor \frac{x + c}{3^d} \right\rfloor.
$$

When a carry $c \ge 1$ overflows into the infinite blank tail $T_1^{\infty}$, it writes the minimal shifted balanced-ternary expansion

$$
\mathrm{balancedTernShift}(c) = \left(d,\; \frac{3^d - 1}{2} + c\right), \qquad d = \lceil \log_3(2c) \rceil.
$$

3. **Unaligned boundary bits:** Whenever a sweep meets unaligned boundary bits (`0`, `1`) not grouped into the macro tokens above (or exhausts the right stack's carry capacity before a boundary defect), `next` falls back to the exact bit-level rules of Section 1.

---

## Structural Notes

1. **Bilateral mixed-radix dynamics (comparison with BMO Problem 11).**
   In [BMO Problem 11](https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad) (and our reflected macro-equivalent [`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`](../../BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB0LD_0RCHHH_1LD0RF_0LE0RA_0RA1LF_0LA1LB.lean)), a mixed-radix base-2/3 odometer sits on one side of the tape next to an unstructured bit-word. Here, *both* sides of the tape carry coupled base-2/3 structure (`bin` / $\div 3$ on the left; $\times 2$ / shifted balanced-ternary on the right), with the blank tape `0000` naturally serving as balanced-ternary `0`. Among the `BB(6)` holdout reductions analyzed in this repository, this is the only machine observed with this bilateral architecture.

2. **A single-step drain primitive resembling Erdős Problem #406 (no equivalence claimed).**
   As formally proved in `drain_mersenne_into_blank`, draining an all-1s $n$-bit binary block $2^n - 1$ into blank right tape produces $n$ doubling gates above the minimal shifted balanced-ternary expansion of $2^n - 1$:

   | $n$ | $2^n - 1$ | $d = \lceil \log_3(2(2^n - 1)) \rceil$ | $(3^d - 1)/2 + (2^n - 1)$ | Shifted base-3 (MSB) | Balanced ternary (MSB) |
   | :---: | :---: | :---: | :---: | :---: | :---: |
   | 1 | 1 | 1 | 2 | `2` | `+` |
   | 2 | 3 | 2 | 7 | `21` | `+0` |
   | 3 | 7 | 3 | 20 | `202` | `+-+` |
   | 4 | 15 | 4 | 55 | `2001` | `+--0` |
   | 5 | 31 | 4 | 71 | `2122` | `+0++` |
   | 6 | 63 | 5 | 184 | `20211` | `+-+00` |
   | 7 | 127 | 6 | 491 | `200012` | `+---0+` |
   | 8 | 255 | 6 | 619 | `211221` | `+00++0` |

   This primitive touches the same base-2 / base-3 digit-representation territory as open problems like [Erdős Problem #406](https://www.erdosproblems.com/406) (which asks whether only finitely many powers $2^n$ use only digits $\{0, 1\}$ in base $3$). **Note:** this is a structural resemblance of one primitive transition, *not* a formal equivalence or implication in either direction between this machine's halting problem and Erdős Problem #406.

---

## Formal Lean 4 Proof & Independent Verification

The formalization lives in [`BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD.lean`](../../BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD.lean) and exports four theorems checked against [`BusyBeaverChallenge.lean`](../../BusyBeaverChallenge.lean) by [`leanprover/comparator`](../../comparator/README.md):

| Theorem | Statement | Axioms |
| :--- | :--- | :--- |
| `is_valid_acceleration` | `IsValidAcceleration target start encode next` | `propext`, `Classical.choice`, `Quot.sound` |
| `isHalt_iff_acceleration` | `IsHalt target ↔ CollatzHalts next start` | `propext`, `Classical.choice`, `Quot.sound` |
| `drain_mersenne_into_blank` | Draining `bin(m + 1, 2^(m + 1) - 1)` into blank tape yields `[×2^(m + 1), tern(d, (3^d - 1)/2 + 2^(m + 1) - 1)]` | `propext`, `Quot.sound` |
| `halting_dbl_cone` | `CollatzHalts next (.fwd l [.dbl k, .b0 0, .b1 0, .b0 0])` for all `k`, `l` | `propext`, `Quot.sound` |

In particular, `next` itself is purely computable and uses only `[propext, Quot.sound]` (zero `Classical.choice`, zero references to `target` or `BusyBeaver.step`).

> *Note on Lean naming:* `CollatzHalts next start` is this repository's generic Lean predicate for halting of an arbitrary partial transition function `next : S → Option S` (`∃ n, ((Option.bind · next)^[n] (some start)).isNone`, defined in `BusyBeaver/Defs/Patterns.lean`). The name is historical from earlier reductions in this repository and does not indicate any connection to the Collatz conjecture.

### Build and verify

From the repository root:

```sh
lake exe cache get
lake build BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD
lake env lean artifacts/bb6_mixed_radix_bistack/Audit.lean
```

On Linux with Bubblewrap installed, the focused independent specification check is:

```sh
lake comparator --config comparator/mixed_radix_bistack.json
```

All four theorems are also registered in `comparator/busy_beaver.json`, and `BusyBeaver.lean` imports the module.

---

## Provenance and AI Assistance

The machine was selected from the community's BB(6) holdout lists. The mixed-radix bi-stack model, Lean 4 equivalence proof, and write-up were developed with AI assistance and verified mechanically by the Lean 4 kernel and `leanprover/comparator`. No claim of mathematical priority, non-halting, or equivalence to Erdős Problem #406 is made.

Software is licensed under Apache-2.0 and prose under CC-BY-4.0 under the repository's licenses.
