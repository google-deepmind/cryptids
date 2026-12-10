# Segmented Half-Tape Reductions (`SegmentedReduction/`)

In a segmented reduction, only one side of the tape needs to obey a strict pattern, while the other side can hold an arbitrary binary word. More generally, each side can follow a different structure and can even be split into several regions (such as a list of words, a unary counter, or a short fixed cap).

A clean example is [`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`](./M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LCHHH.lean), which we will use as a guiding example to explain what a segmented reduction is and how it can be found.

If we run `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` from a blank tape, we observe the following configurations:

```
step       48:   0^inf 1011 <C 1^7 0^inf
step      377:   0^inf 10 1^3 0^14 D> 0 1^13 0^inf
step      819:   0^inf 11 (01)^7 0 11 B> 0 1^32 0^inf
step     1340:   0^inf 10 B> 11 0 1^59 0^inf
```

The left side of the tape has no obvious restriction, and the right side is made of blocks of `0`s and `1`s where every block of `1`s has length at least 2 (isolated `1`s never appear on the right, except possibly a single `1` right next to the head). We keep seeing this tape shape in three head states, `B`, `C`, and `D`, so we denote these configurations by:

```
B(L, R) = 0^inf L B> R 0^inf
C(L, R) = 0^inf L <C R 0^inf
D(L, R) = 0^inf L D> R 0^inf
```

where `L` is any binary word, `<C` reads the cell immediately to its left, and every block of `1`s in `R` has length at least 2 (with at most one extra leading `1` in `C` and `D`). Tracking all three states is natural because each handles a different kind of sweep: `B` flips blocks of `1`s to `0`s moving right (`B> 1^o -> 0^o B>`), `C` flips pairs of `0`s to `1`s moving left (`0^(2q) <C -> <C 1^(2q)`), and `D` converts pairs of `1`s into `10` blocks moving right (`D> 1^(2q) -> (10)^q D>`).

If we watch closely from the beginning, we find more and more instances of `B(L, R)`, `C(L, R)`, and `D(L, R)` (writing `_` for the empty side):

```
step        1:   0^inf 1 B> 0^inf = B(1, _)
step        4:   0^inf 1 <C 11 0^inf = C(1, 11)
step        6:   0^inf 1 B> 111 0^inf = B(1, 111)
step        9:   0^inf 1000 B> 0^inf = B(1000, _)
step       12:   0^inf 1000 <C 11 0^inf = C(1000, 11)
step       17:   0^inf 10 D> 1111 0^inf = D(10, 1111)
step       21:   0^inf 101010 D> 0^inf = D(101010, _)
step       22:   0^inf 101010 <C 1 0^inf = C(101010, 1)
step       25:   0^inf 101010 D> 1 0^inf = D(101010, 1)
step       28:   0^inf 10101011 <C 1 0^inf = C(10101011, 1)
step       31:   0^inf 101011 B> 011 0^inf = B(101011, 011)
step       36:   0^inf 101011100 B> 0^inf = B(101011100, _)
```

From this representation, we can show three things:

1. The machine reaches an instance of the family: here, it reaches `B(1, _)` in 1 step.
2. Once the machine reaches an instance of `B(L, R)`, `C(L, R)`, or `D(L, R)`, it will necessarily either reach a new instance of the family or halt: in other words, the family of configurations is closed.
3. To determine the next instance from the current one, there exist simple rules:

```
Start: B(1, _)

B(L,            1^o   R) -> B(L 0^o,     R)                  (o >= 2)
B(L,            0 1^o R) -> B(L 1 0^o,   R)                  (o >= 2)
B(L,            00    R) -> C(L,         11 R)

C(L 0 1^a,      R)       -> B(L 1,       0^(a - 1) 1 R)      (a >= 1)
C(L 1 0^(2q),   R)       -> C(L 1,       1^(2q) R)           (q >= 1)
C(L 1 0^(2q+1), R)       -> D(L 1 0,     1^(2q) R)           (q >= 0)
C(_,            R)       -> C(_,         11 R)

D(L,            1^(2q) R) -> D(L (10)^q, R)                  (q >= 1)
D(L,            0      R) -> C(L,        1 R)
D(L,            100    R) -> C(L 11,     1 R)
D(L,            101    R) -> halt
```

Here blank cells outside `L` and `R` read as `0`s (so `D(101010, 1)` matches `D(L, 100 R)` and gives `C(10101011, 1)`). Notice that `C(_, R)` simply writes `11` forever and never halts.

Once these three facts are proved, we can forget the machine entirely! Its halting problem is strictly equivalent to the halting problem of the `B(1, _)` trajectory in this system of rules.

`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` is just one example: this directory contains 184 BB(6) machines with segmented reductions. In this example, each half-tape consists of a single region: an arbitrary binary word on the left, and a list of `0^z 1^o` (`o >= 2`) blocks on the right. More generally, the formal Lean definition (`HasSegmentedReduction`) lets each half-tape be partitioned into up to 3 regions, combining lists of words, repeated runs, unary counters, and short fixed caps (for example, [`1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE`](./M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE.lean) splits its right half-tape into a list of blocks, a unary counter `1^c`, and a fixed `10` cap), as long as at least one side obeys a grammar that cannot encode every arbitrary tape.

Segmented reductions have enabled us to prove the non-halting of previously open machines, such as [`1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---`](../../NonHalt/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.lean) and [`1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---`](../../NonHalt/M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.lean). They have also led to huge higher-level accelerations on the open machines: for `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`, accelerating full sweeps across repeated `10` runs gives a simulator that runs more than 10^93,000× faster than an optimized C raw simulator over 1.25 seconds of CPU time.

## Contents

This directory holds **`184` potential cryptids** (`BB(6)` hard holdouts, all novel reductions) whose blank-tape trajectories enter closed dynamic schemas over partitioned half-tapes (`HasSegmentedReduction`) composed of register, word-run, finite-word, and bounded gadget (`w.length ≤ 16`) regions defined in [`BusyBeaver/Defs/Segmented.lean`](../../../Defs/Segmented.lean). All `184` modules export `has_segmented_reduction`.

## Machines (184 Total: 4 Wiki, 180 Ours)

| Machine (`bbchallenge` RLE) | Origin | Proved Properties | Notes | Lean 4 Proof |
| :--- | :--- | :--- | :--- | :--- |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LAHHH.lean`](./M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LAHHH.lean) |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LCHHH.lean`](./M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LCHHH.lean) |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_HHH0LC.lean`](./M_1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_HHH0LC.lean) |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RA_0LC0RE_1LE1LD_0LEHHH_1LF0LC_1RA1LE.lean`](./M_1RB0RA_0LC0RE_1LE1LD_0LEHHH_1LF0LC_1RA1LE.lean) |
| `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RA_0LC0RF_0LB1RD_1LEHHH_1RA0LF_1LE0RC.lean`](./M_1RB0RA_0LC0RF_0LB1RD_1LEHHH_1RA0LF_1LE0RC.lean) |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_HHH0LB.lean`](./M_1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_HHH0LB.lean) |
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RAHHH.lean`](./M_1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RAHHH.lean) |
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RE_1RCHHH_0RD0RC_1LE1LF_1LD1RA_1RC0LF.lean`](./M_1RB0RE_1RCHHH_0RD0RC_1LE1LF_1LD1RA_1RC0LF.lean) |
| `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RF_1LCHHH_1LF1LD_1RE0LD_0RC0RE_1LC1RA.lean`](./M_1RB0RF_1LCHHH_1LF1LD_1RE0LD_0RC0RE_1LC1RA.lean) |
| `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RF_1LCHHH_1RD0LC_0RE0RD_1LF1LC_1LE1RA.lean`](./M_1RB0RF_1LCHHH_1RD0LC_0RE0RD_1LF1LC_1LE1RA.lean) |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE.lean`](./M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE.lean) |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RBHHH.lean`](./M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RBHHH.lean) |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD.lean`](./M_1RBHHH_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD.lean) |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE.lean`](./M_1RBHHH_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE.lean) |
| `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` | Ours (Novel) | `IsClosedSegmentedSystem`, `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE.lean`](./M_1RBHHH_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE.lean) |
| `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH.lean`](./M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH.lean) |
| `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_HHH1LB.lean`](./M_1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_HHH1LB.lean) |
| `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA.lean`](./M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA.lean) |
| `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD.lean`](./M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD.lean) |
| `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LEHHH.lean`](./M_1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LEHHH.lean) |
| `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH.lean`](./M_1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LDHHH.lean) |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RA_1RC0RF_0RD1LE_0LEHHH_1LF1LE_1RA0LC.lean`](./M_1RB0RA_1RC0RF_0RD1LE_0LEHHH_1LF1LE_1RA0LC.lean) |
| `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA.lean`](./M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA.lean) |
| `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.lean`](./M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.lean) |
| `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA.lean`](./M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA.lean) |
| `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE.lean`](./M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE.lean) |
| `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB.lean`](./M_1RBHHH_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB.lean) |
| `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD.lean`](./M_1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LDHHH_0RA0RD.lean) |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.lean`](./M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.lean) |
| `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD.lean`](./M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD.lean) |
| `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH.lean`](./M_1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LCHHH.lean) |
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE.lean`](./M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE.lean) |
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD.lean`](./M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD.lean) |
| `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LC_1LA1RE_0RD0LA_HHH1LB_1LD0RF_0RE1RB.lean`](./M_1RB1LC_1LA1RE_0RD0LA_HHH1LB_1LD0RF_0RE1RB.lean) |
| `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LFHHH_1LCHHH.lean`](./M_1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LFHHH_1LCHHH.lean) |
| `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH.lean`](./M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH.lean) |
| `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LAHHH_1RA0LC.lean`](./M_1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LAHHH_1RA0LC.lean) |
| `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB.lean`](./M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB.lean) |
| `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.lean`](./M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LDHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LDHHH.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LBHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LBHHH.lean) |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RAHHH.lean`](./M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RAHHH.lean) |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA.lean`](./M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA.lean) |
| `1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RAHHH.lean`](./M_1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RAHHH.lean) |
| `1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LAHHH.lean`](./M_1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LAHHH.lean) |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LFHHH_1LA1LF.lean`](./M_1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LFHHH_1LA1LF.lean) |
| `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RA_1LC0RA_0LF0LD_1LEHHH_0LC0LB_1LA0RE.lean`](./M_1RB0RA_1LC0RA_0LF0LD_1LEHHH_0LC0LB_1LA0RE.lean) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RCHHH.lean`](./M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RCHHH.lean) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RCHHH.lean`](./M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RCHHH.lean) |
| `1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RDHHH.lean`](./M_1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RDHHH.lean) |
| `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.lean`](./M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.lean) |
| `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RAHHH.lean`](./M_1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RAHHH.lean) |
| `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_HHH0RA.lean`](./M_1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_HHH0RA.lean) |
| `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_HHH1LB.lean`](./M_1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_HHH1LB.lean) |
| `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0REHHH.lean`](./M_1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0REHHH.lean) |
| `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LFHHH_1LA0LA.lean`](./M_1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LFHHH_1LA0LA.lean) |
| `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RCHHH_1RF0LC.lean`](./M_1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RCHHH_1RF0LC.lean) |
| `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LFHHH_1LA0LE.lean`](./M_1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LFHHH_1LA0LE.lean) |
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RDHHH_1RA1RD.lean`](./M_1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RDHHH_1RA1RD.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LBHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LBHHH.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LCHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LCHHH.lean) |
| `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RBHHH.lean`](./M_1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RBHHH.lean) |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1REHHH.lean`](./M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1REHHH.lean) |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0REHHH.lean`](./M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0REHHH.lean) |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LAHHH.lean`](./M_1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LAHHH.lean) |
| `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_HHH0RE.lean`](./M_1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_HHH0RE.lean) |
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.lean`](./M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.lean) |
| `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RDHHH.lean`](./M_1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RDHHH.lean) |
| `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_HHH1LA.lean`](./M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_HHH1LA.lean) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RDHHH.lean`](./M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RDHHH.lean) |
| `1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RCHHH.lean`](./M_1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RCHHH.lean) |
| `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_HHH0RB.lean`](./M_1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_HHH0RB.lean) |
| `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LBHHH.lean`](./M_1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LBHHH.lean) |
| `1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LBHHH.lean`](./M_1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LBHHH.lean) |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE.lean`](./M_1RBHHH_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE.lean) |
| `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF.lean`](./M_1RBHHH_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF.lean) |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA.lean`](./M_1RBHHH_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA.lean) |

## Lifts (23 Total: 6 `IsHalt`, 17 `IsNotHalt`)

Machines from this reduction class with resolved halting or non-halting proofs (`14` direct lifts, `9` standalone/co-occurring). Upstreamed files in [`NonHalt/`](../../NonHalt/) are self-contained; `14` multi-shard pure-kernel proofs are omitted for repository size and CI limits.

| Machine (`bbchallenge` RLE) | Outcome | Lift | Ref | Lean 4 Proof |
| :--- | :---: | :--- | :--- | :--- |
| `1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---` | `IsHalt` | Standalone | [`busycoq`&nbsp;#82](https://github.com/ccz181078/busycoq/pull/82) | Omitted&nbsp;(multi-shard) |
| `1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC1LF_0RA---` | `IsHalt` | Standalone | [`busycoq`&nbsp;#84](https://github.com/ccz181078/busycoq/pull/84) | Omitted&nbsp;(multi-shard) |
| `1RB0LE_1RC1RB_1LD0RE_1LA1LC_1RB0LF_0LC---` | `IsHalt` | Standalone | [`busycoq`&nbsp;#84](https://github.com/ccz181078/busycoq/pull/84) | Omitted&nbsp;(multi-shard) |
| `1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---` | `IsHalt` | Standalone | [`busycoq`&nbsp;#93](https://github.com/ccz181078/busycoq/pull/93) | Omitted&nbsp;(multi-shard) |
| `1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---` | `IsHalt` | Standalone | [`busycoq`&nbsp;#93](https://github.com/ccz181078/busycoq/pull/93) | Omitted&nbsp;(multi-shard) |
| `1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA---` | `IsHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#83](https://github.com/ccz181078/busycoq/pull/83) | Omitted&nbsp;(multi-shard) |
| `1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF` | `IsNotHalt` | Direct&nbsp;(acceleration) | — | [`M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.lean`](../../NonHalt/M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.lean) |
| `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` | `IsNotHalt` | Direct&nbsp;(acceleration) | — | [`M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.lean`](../../NonHalt/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.lean) |
| `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE` | `IsNotHalt` | Direct&nbsp;(reduction) | — | [`M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.lean`](../../NonHalt/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.lean) |
| `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#97](https://github.com/ccz181078/busycoq/pull/97) | [`M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD.lean`](../../NonHalt/M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD.lean) |
| `1RB0RA_1RC0RD_1RD0LC_1LE1RA_---1LF_1RB0LC` | `IsNotHalt` | Direct&nbsp;(acceleration) | — | [`M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.lean`](../../NonHalt/M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.lean) |
| `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---` | `IsNotHalt` | Direct&nbsp;(guarded) | — | [`M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.lean`](../../NonHalt/M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.lean) |
| `1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LC---` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#57](https://github.com/ccz181078/busycoq/pull/57) | [`M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.lean`](../../NonHalt/M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.lean) |
| `1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---` | `IsNotHalt` | Direct&nbsp;(shared&nbsp;bridge) | — | [`M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.lean`](../../NonHalt/M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.lean) |
| `1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#46](https://github.com/ccz181078/busycoq/pull/46) | [`M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.lean`](../../NonHalt/M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.lean) |
| `1RB0LA_0RC0LE_0RD1RC_1LD1RE_1LA1RF_---0RB` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#107](https://github.com/ccz181078/busycoq/pull/107) | Omitted&nbsp;(multi-shard) |
| `1RB0LD_0RC---_0RD0RF_1LE0LA_1LF1LE_1RA0RD` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#55](https://github.com/ccz181078/busycoq/pull/55) | Omitted&nbsp;(multi-shard) |
| `1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#74](https://github.com/ccz181078/busycoq/pull/74) | Omitted&nbsp;(multi-shard) |
| `1RB0RD_1RC1RB_1LD0LA_1LE0RA_0LF---_0LA0LC` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#55](https://github.com/ccz181078/busycoq/pull/55) | Omitted&nbsp;(multi-shard) |
| `1RB0RE_1RC0LE_0RD---_0RE0RA_1LF0LB_1LA1LF` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#55](https://github.com/ccz181078/busycoq/pull/55) | Omitted&nbsp;(multi-shard) |
| `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#43](https://github.com/ccz181078/busycoq/pull/43) | Omitted&nbsp;(multi-shard) |
| `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#43](https://github.com/ccz181078/busycoq/pull/43) | Omitted&nbsp;(multi-shard) |
| `1RB1RF_0RC0LB_1LD1RE_1LB1RF_---0RF_1RD0RA` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#55](https://github.com/ccz181078/busycoq/pull/55) | Omitted&nbsp;(multi-shard) |
