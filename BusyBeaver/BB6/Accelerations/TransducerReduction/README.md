# Transducer Reductions (`TransducerReduction/`)

In a transducer reduction, the tape holds arbitrary words of bits (or short blocks), and each macro-step sends the head sweeping across a long stretch of one side as a small finite-state machine, rewriting symbols as it passes until it hits a stopping pattern or the blank edge.

The main example is [`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`](./M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF.lean), which we will use as a guiding example to explain what a transducer reduction is and how it can be found.

If we run `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` from a blank tape, we observe the following configurations whenever the head returns to state E:

```
step      121:   0^inf 1010 <E 0011011001101 0^inf
step      299:   0^inf 1010101010010101010101010 <E 0001101 0^inf
step      601:   0^inf <E 010011010011010011010001100011010011011001101 0^inf
step     1200:   0^inf 101010101001010101010101000 <E 0100110100011010011010011010011010001101 0^inf
```

Both sides of the tape are binary words with no obvious numeric structure. We can denote this shape by:

```
E(L, R) = 0^inf L <E R 0^inf
```

where `L` and `R` are binary words. (In the Lean proof, `L` and `R` are stored equivalently as lists of zero-run lengths between `1`s.)

Between two visits to state E, the head inspects the end of `L` (possibly walking left in state F across consecutive `1`s), and may then turn around and sweep right across `R` in states A, B, and C. Here is one such sweep, step by step:

```
step      127:   0^inf <E 010011011001101 0^inf
step      128:   0^inf <F 1010011011001101 0^inf
step      129:   0^inf <D 11010011011001101 0^inf
step      130:   0^inf A> 0011010011011001101 0^inf
step      131:   0^inf 1 B> 011010011011001101 0^inf
step      132:   0^inf 10 C> 11010011011001101 0^inf
step      133:   0^inf 101 B> 1010011011001101 0^inf
step      134:   0^inf 1010 A> 010011011001101 0^inf
step      135:   0^inf 10101 B> 10011011001101 0^inf
step      136:   0^inf 101010 A> 0011011001101 0^inf
step      137:   0^inf 1010101 B> 011011001101 0^inf
step      138:   0^inf 10101010 C> 11011001101 0^inf
step      139:   0^inf 101010101 B> 1011001101 0^inf
step      140:   0^inf 1010101010 A> 011001101 0^inf
step      141:   0^inf 10101010101 B> 11001101 0^inf
step      142:   0^inf 101010101010 A> 1001101 0^inf
step      143:   0^inf 101010101010 <E 0001101 0^inf
```

From step 134 to step 142, the head starts in state A right in front of the original right word (`010011011001101`) and moves strictly to the right across 8 bits (`01001101`), rewriting them into `10101010` while switching between states A, B, and C, until `A>` hits a `1` at step 142 and stops in `<E`.

By watching many sweeps, we can represent this right sweep as a small finite-state transducer `sweep(R)`. Starting in state `A`, it reads bits from the front of `R`, builds the word `w` written onto the left, and stops once it hits a stopping pattern or the end of `R`, returning `(w, R')` where `R'` is whatever remains on the right:

| State | Reads from `R` | Appends to `w` | Next |
| :--- | :--- | :--- | :--- |
| `A` | `0` | `1` | `B` |
| `A` | `1` | `-` | Stop (replace `1` with `0` at front of `R'`) |
| `A` | end of `R` | `10` | Stop |
| `B` | `0` | `0` | `C` |
| `B` | `1` | `0` | `A` |
| `B` | end of `R` | `0` | Stop |
| `C` | `1` | `1` | `B` |
| `C` | `01` | `10` | `B` |
| `C` | `00` | `-` | Stop (keep `00` at front of `R'`) |
| `C` | end of `R` | `-` | Stop |

Each row consumes the matched bits from the front of `R` unless noted otherwise. Since a non-empty right word always ends with `1`, whenever state `C` sees a leading `0`, the next bit always exists, so the remaining word must start with either `01` or `00`.

If we watch closely from the beginning, we find more and more instances of `E(L, R)`:

```
step        5:   0^inf 10 <E 0^inf = E(10, _)
step       14:   0^inf 1010 <E 0^inf = E(1010, _)
step       20:   0^inf <E 01 0^inf = E(_, 01)
step       34:   0^inf 10101010 <E 0^inf = E(10101010, _)
step       40:   0^inf 101000 <E 01 0^inf = E(101000, 01)
step       44:   0^inf 10 <E 001101 0^inf = E(10, 001101)
step       53:   0^inf 1010 <E 0001101 0^inf = E(1010, 0001101)
step       59:   0^inf <E 010001101 0^inf = E(_, 010001101)
step       80:   0^inf 101010101001010 <E 0^inf = E(101010101001010, _)
step       86:   0^inf 1010101010000 <E 01 0^inf = E(1010101010000, 01)
```

From this representation, we can show three things:

1. The machine reaches an instance of `E(L, R)`: here, it reaches `E(10, _)` in 5 steps.
2. Once the machine reaches one instance of `E(L, R)`, it will necessarily either reach a new instance of `E(L', R')` or halt: in other words, the family of configurations `E(L, R)` is closed.
3. To determine the next instance `E(L', R')` from `E(L, R)`, there exist simple rules, which only look at the end of `L` (including any run `1^k` of `k >= 0` consecutive `1`s):

```
Start: E(10, _)
E(L 1,           R) -> halt
E(L 10  1^k 0,   R) -> E(L 00,     0 1^k R)
E(L 100 1^k 0,   R) -> E(L,        001 1^k 1 R)
E(L 000 1^k 1 0, R) -> E(L 1010,   0 1^k R)
E(L 0000,        R) -> E(L 1010 w, R')           where (w, R') = sweep(R)
```

Here blank cells outside `L` and `R` read as `0`s. For example, in `E(10, _)`, the left word `10` is read as `00010`, so the fourth rule applies with `L = _`, `k = 0`, and `R = _`, giving `E(1010, _)`. In `E(_, 010011011001101)` (step 127 above), the empty left word reads as `0000`, so the last rule applies: `sweep(010011011001101)` returns `(10101010, 0001101)`, landing on `E(101010101010, 0001101)`.

Once these three facts are proved, we can forget the machine entirely! Its halting problem is strictly equivalent to the halting problem of the `E(10, _)` trajectory in this system of rules.

`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` is just one example: this directory contains 10 BB(6) machines with transducer reductions. The resulting problem is a string-rewriting problem: we repeatedly transform words by scanning through them and rewriting their bits (or short blocks) one by one, and ask whether a specific local pattern (here, `L` ending in `1`) ever appears. Only the details change from one machine to another: the block alphabet (such as zero-run blocks `0^d 1` and `0^d 11` or separator-tagged runs of `1`s), the number of states in the sweep, and the local pattern that triggers halting.

Transducer reductions have enabled us to build higher-level accelerations directly on top of them. For example, for [`1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`](./M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean), the initial reduction tracks two stacks `E(L, R)` of `0^(d+1) 1` and `0^(d+1) 11` blocks, with a right-sweep transducer across `R`. Because starting from an empty left stack `L = []` the machine always returns to `L = []` within at most two steps of the initial acceleration (unless it halts), the proof builds a second acceleration directly on top of the first that restricts to those `L = []` returns, eliminating the left side completely and leaving a single-sided system `E_HL(R) -> E_HL(R')`. Measured over 1.25 seconds of CPU time against an optimized C raw simulator, our higher-level accelerations run more than 900× faster for `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`, more than 10^116× faster for `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`, and more than 10^476× faster for [`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`](./M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA.lean) (and the speedup keeps growing the longer they run).

## Contents

This directory holds the **`10` transducer `BB(6)` holdout problems** (all novel `IsValidAcceleration` reductions; [`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`](./M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA.lean) belongs to the *BMO Problem 11* odometer family).

## Machines (10 Total)

| Machine (`bbchallenge` RLE) | Origin | Proved Properties | State Space / Notes | Lean 4 Proof |
| :--- | :--- | :--- | :--- | :--- |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | Ours (Novel) | `IsValidAcceleration` | $E(L, R) \in \mathbb{N}^{\ast} \times \mathbb{N}^{\ast}$ (from $E([1], \varepsilon)$) | [`M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF.lean`](./M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF.lean) |
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | Ours (Novel) | `IsValidAcceleration` (`State`, `HighLevelState`) | $E(L, R) \to E_{\mathrm{HL}}(R) \in (\mathbb{N} \times \lbrace 0, 1 \rbrace)^{\ast}$ (from $E([(1, 0)], [(0, 0)])$) | [`M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean`](./M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean) |
| `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` | Ours (Novel) | `IsValidAcceleration` | $D(L, R) \in (\mathbb{N} \times \lbrace 0, 1 \rbrace)^{\ast} \times (\mathbb{N} \times \lbrace 0, 1, 2 \rbrace)^{\ast}$ (from $D(\varepsilon, [(1, 0)])$) | [`M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB.lean`](./M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB.lean) |
| `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | Ours (Novel) / [BMO 11](https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad) class | `IsValidAcceleration` | $M_0(L, R) \in (\mathbb{N} \times \lbrace 1, 2, 3, 4 \rbrace)^{\ast} \times (\mathbb{N} \times \lbrace 1, 2, 3, 4 \rbrace)^{\ast}$ (from $M_0([(0, 1), (0, 1)], [(1, 1)])$); [BMO 11](https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad) odometer equivalence class (`Hardness.lean`) | [`M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA.lean`](./M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RAHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RAHHH.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0REHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0REHHH.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LAHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LAHHH.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RAHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RAHHH.lean) |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LDHHH.lean`](./M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LDHHH.lean) |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH.lean`](./M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH.lean) |

## Lifts (3 Total: 0 `IsHalt`, 3 `IsNotHalt`)

Machines from this reduction class with resolved halting or non-halting proofs (`2` direct lifts, `1` standalone/co-occurring). All `3` multi-shard pure-kernel proofs are omitted for repository size and CI limits.

| Machine (`bbchallenge` RLE) | Outcome | Lift | Ref | Lean 4 Proof |
| :--- | :---: | :--- | :--- | :--- |
| `1RB0LD_0RC---_0LD0RF_1LE1LD_0LA0RD_0RB1RA` | `IsNotHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#54](https://github.com/ccz181078/busycoq/pull/54) | Omitted&nbsp;(multi-shard) |
| `1RB0LF_1LC0RD_1LA1LC_---0RE_0RB1RA_1LC1LF` | `IsNotHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#54](https://github.com/ccz181078/busycoq/pull/54) | Omitted&nbsp;(multi-shard) |
| `1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_---0LA` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#43](https://github.com/ccz181078/busycoq/pull/43) | Omitted&nbsp;(multi-shard) |

## Transducer Reduction Equations (4 Examples)

### [`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`](./M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF.lean)

Over zero-run stacks $E(L, R)$ with $L, R \in \mathbb{N}^{\ast}$, define the 3-mode right transducer $\Sigma_R$ over modes $m \in \lbrace \mathsf{a}, \mathsf{b}, \mathsf{c} \rbrace$ by $\Sigma_R(\mathsf{a}, L, \varepsilon) = E([1] \cdot L, \varepsilon)$, $\Sigma_R(\mathsf{b}, L, \varepsilon) = E(\iota(L), \varepsilon)$, $\Sigma_R(\mathsf{c}, L, \varepsilon) = E(L, \varepsilon)$, and $\Sigma_R(m, L, [d] \cdot R_t) = \psi_d(m, L, R_t)$, where

$$
\begin{aligned}
  \psi_0(\mathsf{a}, L, R_t) &= E(L, \iota(R_t)), &
  \psi_{d+1}(\mathsf{a}, L, R_t) &= \psi_d(\mathsf{b}, [0] \cdot L, R_t), \\
  \psi_0(\mathsf{b}, L, R_t) &= \Sigma_R(\mathsf{a}, \iota(L), R_t), &
  \psi_{d+1}(\mathsf{b}, L, R_t) &= \psi_d(\mathsf{c}, \iota(L), R_t), \\
  \psi_0(\mathsf{c}, L, R_t) &= \Sigma_R(\mathsf{b}, [0] \cdot L, R_t), &
  \psi_1(\mathsf{c}, L, R_t) &= \Sigma_R(\mathsf{b}, [1] \cdot L, R_t), \\
  \psi_{d+2}(\mathsf{c}, L, R_t) &= E(L, [d + 2] \cdot R_t),
\end{aligned}
$$

and define the left sweep $\Sigma_L$ by

$$
\Sigma_L(L, R) = \begin{cases}
  \Sigma_R(\mathsf{a}, \varepsilon, [2] \cdot R) & \text{if } L = \varepsilon, \\
  \Sigma_L(L_t, [0] \cdot R) & \text{if } L = [0] \cdot L_t, \\
  \Sigma_R(\mathsf{b}, \iota(L_t), [0] \cdot R) & \text{if } L = [1] \cdot L_t, \\
  E(L_t, [2] \cdot R) & \text{if } L = [2] \cdot L_t, \\
  \Sigma_R(\mathsf{a}, [a] \cdot L_t, [2] \cdot R) & \text{if } L = [a + 3] \cdot L_t.
\end{cases}
$$

Starting from $s_0 = E([1], \varepsilon)$ (after 5 TM steps),

$$
T(E(\varepsilon, R)) = \Sigma_L(\varepsilon, [0] \cdot R), \qquad T(E([0] \cdot L_t, R)) = \mathrm{Halt}, \qquad T(E([a + 1] \cdot L_t, R)) = \Sigma_L([a] \cdot L_t, [0] \cdot R).
$$

### [`1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`](./M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean)

Over pair stacks $E(L, R)$ with entries $(a, b) \in \mathbb{N} \times \lbrace 0, 1 \rbrace$, write $\iota_H(\varepsilon) = \varepsilon$ and $\iota_H([(a, b)] \cdot X) = [(a + 1, b)] \cdot X$. Over return modes $\mathcal{M} = \lbrace r_{01}, r_{10}, r_{11}, r_{21} \rbrace$, define $u_{01}, u_{111}, u_{11}$ by

$$
\begin{aligned}
  u_{01}(r_{01}, R') &= (r_{01}, [(0, 0)] \cdot R'), & u_{01}(r_{10}, R') &= (r_{10}, [(0, 0)] \cdot R'), \\
  u_{01}(r_{11}, R') &= (r_{10}, [(0, 1)] \cdot R'), & u_{01}(r_{21}, R') &= (r_{11}, [(0, 0)] \cdot \iota_H(R')), \\
  u_{111}(r_{01}, R') &= (r_{01}, [(0, 1)] \cdot R'), & u_{111}(r_{10}, R') &= (r_{11}, [(0, 0)] \cdot R'), \\
  u_{111}(r_{11}, R') &= (r_{11}, [(0, 1)] \cdot R'), & u_{111}(r_{21}, R') &= (r_{21}, [(0, 1)] \cdot R'), \\
  u_{11}(r_{01}, R') &= (r_{21}, R'), & u_{11}(r_{10}, R') &= (r_{01}, [(0, 0)] \cdot R'), \\
  u_{11}(r_{11}, R') &= (r_{01}, [(0, 1)] \cdot R'), & u_{11}(r_{21}, R') &= (r_{11}, [(0, 1)] \cdot R'),
\end{aligned}
$$

and define the right bounce $\mathcal{B}$ on $R \in (\mathbb{N} \times \lbrace 0, 1 \rbrace)^{\ast}$ by

$$
\mathcal{B}(R) = \begin{cases}
  (r_{11}, \varepsilon) & \text{if } R = \varepsilon, \\
  u_{01}(\mathcal{B}(R_1)) & \text{if } R = [(0, 0)] \cdot R_1, \\
  (r_{01}, \iota_H(R_1)) & \text{if } R = [(0, 1)] \cdot R_1, \\
  u_{111}(\mathcal{B}(R_1)) & \text{if } R = [(1, 0)] \cdot R_1, \\
  (r_{01}, [(0, 0)] \cdot R_1) & \text{if } R = [(1, 1)] \cdot R_1, \\
  u_{11}(u_{01}(\mathcal{B}(R_1))) & \text{if } R = [(2, 0)] \cdot R_1, \\
  (r_{21}, \iota_H(R_1)) & \text{if } R = [(2, 1)] \cdot R_1, \\
  \mathrm{Halt} & \text{if } R = [(3, b)] \cdot R_1 \text{ for any } b \in \lbrace 0, 1 \rbrace, \\
  (r_{11}, [(d + 1, b)] \cdot R_1) & \text{if } R = [(d + 4, b)] \cdot R_1.
\end{cases}
$$

Starting from $s_0 = E([(1, 0)], [(0, 0)])$ (after 4 TM steps), $T(E(L, \varepsilon)) = \kappa(L, (r_{11}, \varepsilon))$, $T(E(L, [(0, b)] \cdot R_1)) = \zeta_0(L, b, R_1)$, and $T(E(L, [(d + 1, b)] \cdot R_1)) = \kappa(L, \mathcal{B}([(d, b)] \cdot R_1))$ (returning $\mathrm{Halt}$ whenever $\mathcal{B}$ halts), where the finite boundary maps $\kappa$ (`closeRet`) and $\zeta_0$ (`stepZero`) are given in [`M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean`](./M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean).

**High-level acceleration ($T_{\mathrm{HL}}$):** Restricting to the $L = \varepsilon$ Poincaré return section eliminates both the left stack $L$ and the boundary tables $\kappa, \zeta_0$ on $E_{\mathrm{HL}}(R) := E(\varepsilon, R)$. With $\xi(r_{01}, R') = E_{\mathrm{HL}}([(0, 1)] \cdot R')$, $\xi(r_{10}, R') = E_{\mathrm{HL}}([(0, 0), (0, 0)] \cdot R')$, $\xi(r_{11}, R') = E_{\mathrm{HL}}([(0, 0), (0, 1)] \cdot R')$, and $\xi(r_{21}, R') = E_{\mathrm{HL}}([(1, 0), (0, 1)] \cdot R')$, starting from $s_{0,\mathrm{HL}} = E_{\mathrm{HL}}([(0, 1)])$ (1 `next` step from $s_0$):

$$
T_{\mathrm{HL}}(E_{\mathrm{HL}}(R)) = \begin{cases}
  E_{\mathrm{HL}}([(0, 0), (0, 1)]) & \text{if } R = \varepsilon, \\
  E_{\mathrm{HL}}([(1, 0)] \cdot \iota_H(R_1)) & \text{if } R = [(0, 0)] \cdot R_1, \\
  E_{\mathrm{HL}}([(1, 0), (0, 0)] \cdot R_1) & \text{if } R = [(0, 1)] \cdot R_1, \\
  \xi(\mathcal{B}([(d, b)] \cdot R_1)) & \text{if } R = [(d + 1, b)] \cdot R_1 \text{ (or } \mathrm{Halt} \text{ if } \mathcal{B} \text{ halts)}.
\end{cases}
$$

### [`1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`](./M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB.lean)

Over asymmetric pair stacks $D(L, R)$ with $L \in (\mathbb{N} \times \lbrace 0, 1 \rbrace)^{\ast}$ and $R \in (\mathbb{N} \times \lbrace 0, 1, 2 \rbrace)^{\ast}$, starting from $s_0 = D(\varepsilon, [(1, 0)])$ (after 3 TM steps):

- When $L = \varepsilon$, $T(D(\varepsilon, \varepsilon)) = D([(0, 0)], [(1, 0)])$ and $T(D(\varepsilon, [(d_1, c_1)] \cdot R')) = \mathrm{runBR}(0, \varepsilon, d_1 + 1, c_1, R')$.
- When $L = [(a, b)] \cdot L'$, $T$ peels $q = \lfloor a/4 \rfloor$ blocks $[(2, 0)]^q$ onto $R$ to form $R_1 = [(2, 0)]^q \cdot R$ and branches on $(a \bmod 4, b)$, halting immediately when $a \equiv 2 \pmod{4}$ and either $L' = \varepsilon$ or $b = 1$, and otherwise invoking the left cascade `runB` or right cascade `runBR` defined in [`M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB.lean`](./M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB.lean) (where `runB` also halts whenever it reaches top residue $a' = 2$ with $L'' = \varepsilon$, or $a' = 2$ and $b' = 1$ with non-empty $L''$).

### [`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`](./M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA.lean)

Over $(1, 4)$-separator stacks $M_0(L, R)$ with $L, R \in (\mathbb{N} \times \lbrace 1, 2, 3, 4 \rbrace)^{\ast}$, define $\tilde{\tau}(\varepsilon) = [(0, 1)]$ and $\tilde{\tau}(X) = X$ for $X \ne \varepsilon$, and for $s \in \lbrace 1, 2, 3, 4 \rbrace$ define $\pi_s$ by

$$
\pi_s(\varepsilon) = \varepsilon, \qquad \pi_1([(a, b')] \cdot X) = [(a + 1, b')] \cdot X, \qquad \pi_{k+1}([(a, b')] \cdot X) = [(0, k), (a, b')] \cdot X \quad (k \in \lbrace 1, 2, 3 \rbrace).
$$

Starting from $s_0 = M_0([(0, 1), (0, 1)], [(1, 1)])$ (after 6 TM steps),

$$
T(M_0(L, R)) = \begin{cases}
  \mathcal{D}(1, L, \varepsilon) & \text{if } R = \varepsilon, \\
  \mathcal{D}(1, L, \pi_s(R_t)) & \text{if } R = [(0, s)] \cdot R_t, \\
  M_0([(0, 1)] \cdot \tilde{\tau}(L), \pi_s(R_t)) & \text{if } R = [(1, s)] \cdot R_t, \\
  M_0([(0, 2)] \cdot \tilde{\tau}(L), \pi_s(R_t)) & \text{if } R = [(2, s)] \cdot R_t, \\
  \mathrm{Halt} & \text{if } R = [(a, s)] \cdot R_t \text{ with } a \ge 3,
\end{cases}
$$

where $\mathcal{D}$ (`stepD`) peels $[(0, 1), (0, 1)]$ pairs on $L$ and, on $[(0, 1), (1, 4)] \cdot L_2$ with $L_2 \ne \varepsilon$, invokes the 6-state carry transducer `evalStage3` over $\mathcal{F} = \lbrace f_{00}, \dots, f_{05} \rbrace$ (halting at `stepD` or `evalQ0Aux` on any head block $[(a, s)] \cdot X$ with $a \ge 2$, and at `stepBit1` on carry state $f_{05}$); see [`M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA.lean`](./M_1RBHHH_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA.lean) for full definitions.
