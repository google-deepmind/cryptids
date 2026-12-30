# Word-Run Stack Reductions (`WordRunReduction/`)

In a word-run reduction, both sides of the tape are made of repeated short words, such as `(10)^a` or `(001)^b`, whose number of blocks can grow over time. Instead of stepping bit by bit, the machine consumes and rewrites whole runs of these short words in a single macro-step.

A clean example is [`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---`](./M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean), which we will use as a guiding example to explain what a word-run reduction is and how it can be found.

If we run `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` from a blank tape, we observe the following configurations:

```
step      390:   0^inf 1^5 10 1^4 10 1 E> (001)^3 0^inf
step     1386:   0^inf 1 (10)^2 1^4 10 1^4 (10)^3 1^4 (10)^2 B> 1 (001)^4 0^inf
step     2780:   0^inf 1 (10)^2 1^6 (10)^5 1^2 10 1^2 10 B> 0^3 1 (001)^3 0^5 1 0^inf
step     3487:   0^inf 1 (10)^2 1^6 (10)^2 1^2 (10)^2 1^4 (10)^2 1 E> (001)^6 0^inf
```

The left side of the tape is always made of alternating runs of `1`s and `10`s, and the right side is made of runs of `001`, `0`, and `1`. We keep seeing this tape shape in two head states, `B` and `E`, so we denote these configurations by:

```
B(L, R) = 0^inf L B> R 0^inf
E(L, R) = 0^inf L E> R 0^inf
```

where `L` is a list of runs of `1` and `10` (always ending with a `1` in `E(L, R)`), and `R` is a list of runs of `001`, `0`, and `1`. Tracking both `B` and `E` is natural because each handles a different kind of run: `E` converts runs of `001` into `1`s moving right (`E> (001)^c -> 1^(3c) E>`), while `B` converts pairs of `1`s into `10` blocks moving right (`B> 1^(2q) -> (10)^q B>`) and turns around on `0` (sweeping left across any adjacent `1^a` run and flipping it into `0^a` on the right before returning to `B`).

If we watch closely from the beginning, we find more and more instances of `B(L, R)` and `E(L, R)` (writing `_` for the empty side):

```
step        1:   0^inf 1 B> 0^inf = B(1, _)
step        8:   0^inf 1^2 10 B> 0^inf = B(1^2 10, _)
step       11:   0^inf 1 10 B> 0 1 0^inf = B(1 10, 0 1)
step       14:   0^inf 10 B> 0 1^2 0^inf = B(10, 0 1^2)
step       17:   0^inf B> 0 1^3 0^inf = B(_, 0 1^3)
step       22:   0^inf 1 10 B> 1^3 0^inf = B(1 10, 1^3)
step       25:   0^inf 1 (10)^2 1 E> 0^inf = E(1 (10)^2 1, _)
step       27:   0^inf 1 (10)^2 1^3 B> 0^inf = B(1 (10)^2 1^3, _)
step       38:   0^inf 1^3 10 B> 0^3 1 0^inf = B(1^3 10, 0^3 1)
step       41:   0^inf 1^2 10 B> 0 1 001 0^inf = B(1^2 10, 0 1 001)
```

From this representation, we can show three things:

1. The machine reaches an instance of the family: here, it reaches `B(1, _)` in 1 step.
2. Once the machine reaches an instance of `B(L, R)` or `E(L, R)`, it will necessarily either reach a new instance of the family or halt: in other words, the family of configurations is closed.
3. To determine the next instance from the current one, there exist simple rules acting directly on the word runs next to the head:

```
Start: B(1, _)

B(L,           1^(2q)     R) -> B(L (10)^q,    R)               (q >= 1)
B(L,           1^(2q + 1) R) -> E(L (10)^q 1,  R)               (q >= 0)
B(1^a,         0          R) -> B(1^(a + 2) 0, R)               (a >= 0)
B(L 1 10 1^a,  0          R) -> B(L 10,        0^(a + 1) 1 R)   (a >= 0)
B(10 1^a,      0          R) -> B(_,           0^(a + 1) 1 R)   (a >= 0)
B(L 10 10 1^a, 0          R) -> B(L 11 10,     0^a 1 R)         (a >= 0)

E(L, (001)^c R) -> E(L 1^(3c), R)                               (c >= 1)
E(L, 000     R) -> B(L 11,     0 R)
E(L, 0100    R) -> B(L 1110,   R)
E(L, 0101    R) -> B(L 0,      000 R)
E(L, 1       R) -> B(L 0,      R)
E(L, 011     R) -> halt
```

Here blank cells on the right read as `0`s (so `E(L, _)` matches `E(L, 000 _)` and gives `B(L 11, _)`), and `1^(2q)`, `1^(2q + 1)`, and `(001)^c` match the maximal leading run (`R` does not begin with `1` in the first two `B` rules or with `001` in the first `E` rule).

Once these three facts are proved, we can forget the machine entirely! Its halting problem is strictly equivalent to the halting problem of the `B(1, _)` trajectory in this system of rules.

`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` is just one example: this directory contains 22 BB(6) machines with word-run reductions. The resulting problem is a block-rewriting problem on two stacks of word runs: each step updates the run counts right next to the head, converting runs of one short word into runs of another (such as `(001)^c` into `1^(3c)` or `1^(2q)` into `(10)^q`), splitting or merging neighboring runs, and checking for a local halting pattern (here, `011` in front of `E`). In the formal Lean definition (`HasWordRunReduction`), both sides must use small finite vocabularies of short words that cannot encode every arbitrary tape, and the machine must sweep across unbounded runs of those words.

The `B`/`E` system above is a slightly simpler presentation. In the formal Lean proof, tracking `<C` and `F>` eliminates unbounded `1^k` runs on the right, keeping `R` over `{001, 00, 01, 011, 0011}`, which never contains `111`.

Word-run reductions have also enabled us to build much faster higher-level accelerations directly on top of them. For `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---`, grouping the left-hand runs into pairs of bits reveals a binary counter hidden inside the tape. Accelerating full counter jumps gives a simulator that runs more than 10^8,300× faster than an optimized C raw simulator over 1.25 seconds of CPU time (and the speedup keeps growing the longer it runs). On other word-run machines, such as [`1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`](./M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.lean), the same idea reaches speedups of more than 10^28,000×.

## Contents

This directory holds **`22` potential cryptids** (`BB(6)` hard holdouts, all novel reductions) whose blank-tape trajectories enter closed invariant-relative word-run stack systems (`HasWordRunReduction`) with bottom accumulator registers and Kraft–McMillan nowhere-dense half-tape block families defined in [`BusyBeaver/Defs/WordRun.lean`](../../../Defs/WordRun.lean).

## Machines (22 Total: 0 Wiki, 22 Ours)

| Machine (`bbchallenge` RLE) | Origin | Proved Properties | Notes | Lean 4 Proof |
| :--- | :--- | :--- | :--- | :--- |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.lean`](./M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.lean) |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.lean`](./M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.lean) |
| `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.lean`](./M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.lean) |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD.lean`](./M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD.lean) |
| `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.lean`](./M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.lean) |
| `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC.lean`](./M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC.lean) |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH.lean`](./M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH.lean) |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean`](./M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean) |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean`](./M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean) |
| `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.lean`](./M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.lean) |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.lean`](./M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.lean) |
| `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.lean`](./M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.lean) |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.lean`](./M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.lean) |
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.lean`](./M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.lean) |
| `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.lean`](./M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.lean) |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA.lean`](./M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA.lean) |
| `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.lean`](./M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.lean) |
| `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB.lean`](./M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB.lean) |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean`](./M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean) |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH.lean`](./M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH.lean) |
| `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA.lean`](./M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA.lean) |
| `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` | Ours (Novel) | `HasWordRunReduction` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD.lean`](./M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD.lean) |

## Lifts (2 Total: 0 `IsHalt`, 2 `IsNotHalt`)

Machines from this reduction class with resolved non-halting proofs (`1` direct lift, `1` standalone). Upstreamed files are in [`NonHalt/`](../../NonHalt/).

| Machine (`bbchallenge` RLE) | Outcome | Lift | Ref | Lean 4 Proof |
| :--- | :---: | :--- | :--- | :--- |
| `1RB0LE_1RC---_1RD1RE_1LA0RF_0RC0LA_0LC0RB` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#44](https://github.com/ccz181078/busycoq/pull/44) | [`M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.lean`](../../NonHalt/M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.lean) |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#176](https://github.com/ccz181078/busycoq/pull/176) | [`M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.lean`](../../NonHalt/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.lean) |
