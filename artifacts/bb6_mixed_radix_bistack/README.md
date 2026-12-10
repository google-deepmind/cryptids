# BB(6) Mixed-Radix Bi-Stack Machine (`1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`)

This note presents the undecided 6-state, 2-symbol Busy Beaver holdout

```text
1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD
```

as a machine of **potential interest** to the Busy Beaver community and a **potential candidate** for a [Beaver Mathematical Olympiad (BMO)](https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad)-style problem, together with a kernel-verified Lean 4 equivalence proof reducing its halting problem to a pure bilateral base-2 / shifted balanced-base-3 stack system:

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

## BMO-Style Problem Statement

Strip away the 6 control states and read the tape outward from the active boundary as **two coupled mixed-radix stacks** $(L, R)$ plus a sweep direction ($\to$ or $\leftarrow$):

- **Left stack $L$** (closest-to-head first): packed LSB-first **binary blocks** $\mathrm{bin}(m, v)$ with $0 \le v < 2^m$ (digits $0_2 = \texttt{010110}$, $1_2 = \texttt{000110}$), interleaved with **base-3 division gates** $\div 3^k$ ($D_3 = \texttt{0110}$), plus occasional unaligned boundary bit runs (`0^k`, `1^k`).
- **Right stack $R$** (closest-to-head first): **base-2 doubling gates** $\times 2^k$ ($M = \texttt{011011}$), interleaved with packed LSB-first **shifted balanced-ternary blocks** $\mathrm{tern}(d, x)$ with $0 \le x < 3^d$ (digits $T_0 = \texttt{0111}$, $T_1 = \texttt{0000}$, $T_2 = \texttt{0110}$, encoding $\{-1, 0, +1\} + 1$), sitting on top of an infinite blank tail of $T_1 = \texttt{0000}$ cells (balanced-ternary $0$), plus occasional boundary bit runs (`0^k`, `1^k`).

### Atomic Gate Rules

On aligned blocks, the raw Turing machine executes seven unconditional multi-step gate laws between the rightward carry mode `B>` and the leftward drain mode `<D`:

| Mode & Input | Result | Raw Steps | Arithmetic Meaning |
| :--- | :--- | :---: | :--- |
| `B> T_0` (`0111`) | `<D T_1` (`0000`) | 7 | Increment trit $0 \to 1$, bounce left |
| `B> T_1` (`0000`) | `<D T_2` (`0110`) | 5 | Increment blank trit $1 \to 2$, bounce left |
| `B> T_2` (`0110`) | `D_3 B>` | 6 | Overflow trit $2 \to 0$, push $\div 3$ gate left, carry right |
| `B> M` (`011011`) | `1_2 B>` | 8 | Double carry across $\times 2$, push binary $1$ left |
| `1_2 <D` (`000110`) | `0_2 B>` | 3 | Decrement binary $1 \to 0$, emit $+1$ carry right |
| `0_2 <D` (`010110`) | `<D M` | 10 | Borrow from binary $0$, restore $\times 2$ gate right |
| `D_3 <D` (`0110`) | `<D T_0` | 12 | Reset $\div 3$ gate back to trit $0$ on right |
| `B> 010` | **Halt** | 2 | Enter `(F, 0)` (unique halting doorway) |

### Packed Mixed-Radix Sweeps

Composing these atomic laws yields the exact accelerated transition map `next : State → Option State`:

1. **Leftward drain ($\leftarrow$):** Draining a prefix of binary blocks $\mathrm{bin}(m, v)$ and division gates $\div 3^k$ from $L$ evaluates the mixed-radix composition
   $$M \mapsto 2^m M + v \qquad \text{and} \qquad M \mapsto \left\lfloor \frac{M}{3^k} \right\rfloor,$$
   converting each binary block into a $\times 2^m$ gate and each $\div 3^k$ gate into the base-3 remainder $M \bmod 3^k$ on $R$, then injecting the resulting carry $M$ rightward.
2. **Rightward carry ($\to$):** Injecting a carry $c$ into $R$ multiplies across doubling gates ($c \mapsto 2^m c$) and carry-adds into base-3 blocks:
   $$x \mapsto (x + c) \bmod 3^d, \qquad c \mapsto \left\lfloor \frac{x + c}{3^d} \right\rfloor.$$
   When a carry $c \ge 1$ overflows into the infinite blank tail ($T_1^\infty$), it writes the minimal shifted balanced-ternary expansion
   $$\mathrm{balancedTernShift}(c) = \left(d,\; \frac{3^d - 1}{2} + c\right), \qquad d = \lceil \log_3(2c) \rceil.$$
3. **Boundary seams & halting:** Whenever a sweep meets unaligned boundary bits (`0^k`, `1^k`) or exhausts the right stack's carry capacity before a boundary defect, a fixed finite set of local bit-rewrite rules (`singleStepB`, `singleStepD`) resolves the seam. The system halts (`next s = none`) if and only if the right-moving head reaches a zero-capacity boundary exposing the 3-bit pattern `010`.

**Problem.** Starting from the blank tape (`start = init`), does iterating `next` ever reach a halting configuration?

By the formally proved theorem `isHalt_iff_acceleration`:
$$\mathrm{IsHalt}(\texttt{1RB1LE\_0RC0RB\_1RD1RF\_1LA0LE\_0LD0LB\_---0RD}) \iff \mathrm{CollatzHalts}(\mathrm{next}, \mathrm{start}).$$

---

## Why This Machine May Be of Interest

1. **Bilateral mixed-radix dynamics (a potential relative of BMO Problem 11).**
   In [BMO Problem 11](https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad) (and our reflected macro-equivalent [`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`](../../BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB0LD_0RCHHH_1LD0RF_0LE0RA_0RA1LF_0LA1LB.lean)), a mixed-radix base-2/3 odometer sits on one side of the tape next to an unstructured bit-word. Here, *both* sides of the tape carry coupled coprime-radix structure (`bin` / $\div 3$ on the left; $\times 2$ / shifted balanced-ternary on the right), with the blank tape `0000` naturally serving as balanced-ternary `0`. Among the BB(6) holdout reductions analyzed in this repository, this is the only machine observed with this bilateral architecture.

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

3. **Clean empirical attractor alongside live halting configurations.**
   Evaluating `next` from `start` shows the machine rapidly building mixed-radix stacks and, by accelerated step `1918`, arriving at a clean configuration consisting of a 9-element collar `PFX1`, ten doubling gates $\times 2^{10}$, and a pure $\{\times 2, \mathrm{tern}\}^{\ast}$ tail:

   ```text
   step    0: init
   step    1: →  L=[1^1]                               R=[]
   step    2: ←  L=[1^1]                               R=[tern(1, 2)]
   step    5: ←  L=[0^1, 1^1]                          R=[tern(1, 0), 1^1]
   step    6: ←  L=[]                                  R=[×2^1, 1^2]
   step    8: ←  L=[0^2, bin(1, 1), 0^1, 1^1]          R=[tern(1, 2)]
   step   10: ←  L=[0^1, 1^1, bin(1, 1), 0^1, 1^1]     R=[tern(2, 6)]
   step   15: ←  L=[0^1, bin(1, 1), 0^1, 1^3, 0^2, 1^1] R=[tern(2, 6)]
   ...
   step 1918: ←  L=[]  R=[0^2, tern(1, 2), 0^3, ×2^3, tern(1, 2), 0^3, tern(1, 1), ×2^3, tern(3, 3),
                          ×2^10, tern(2, 3), ×2^1, tern(2, 8), ×2^5, tern(3, 5), ×2^1, tern(4, 24)]
   ```

   Empirically (unverified accelerated simulation beyond the Lean proof), the orbit enters a 4-sweep ladder alternating between two fixed collars (`PFX1` / `PFX2`) followed by growing $\times 2^n$ blocks and pure $\{\times 2, \mathrm{tern}\}^{\ast}$ tails, tracked past $10^{206}$ raw TM steps with the binary-to-ternary width ratio approaching $\log_2 3$. Yet halting remains live: `halting_dbl_cone` proves an infinite doubling-gate halting family directly on `next`, and concrete pure-tail perturbations sharing the exact 128-bit step-`1918` prefix `PFX1 ++ [×2^10]` — such as `PFX1 ++ [×2^10, tern(7, 2035)]` — halt in `161` accelerated steps.

4. **Potential open direction for the community.**
   The current formal reduction `next` is exact on all configurations, which means it still carries local seam rules (`singleStepB`, `singleStepD`) alongside the mixed-radix sweeps. A natural next question is whether the post-transient `PFX1`/`PFX2` regime can be compressed into a compact standalone recurrence purely on $\{\times 2, \mathrm{tern}\}^{\ast}$ words — either sharpening it into a concise BMO-length problem or uncovering an invariant that resolves the machine.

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
