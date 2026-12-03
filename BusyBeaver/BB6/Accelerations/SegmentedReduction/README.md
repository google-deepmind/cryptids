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

`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` is just one example: this directory contains 15 BB(6) machines with segmented reductions. In this example, each half-tape consists of a single region: an arbitrary binary word on the left, and a list of `0^z 1^o` (`o >= 2`) blocks on the right. More generally, the formal Lean definition (`IsSegmentedCryptid`) lets each half-tape be partitioned into up to 3 regions, combining lists of words, repeated runs, unary counters, and short fixed caps (for example, [`1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE`](./M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE.lean) splits its right half-tape into a list of blocks, a unary counter `1^c`, and a fixed `10` cap), as long as at least one side obeys a grammar that cannot encode every arbitrary tape.

Segmented reductions have enabled us to prove the non-halting of previously open machines, such as [`1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---`](../../NonHalt/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.lean) and [`1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---`](../../NonHalt/M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.lean). They have also led to huge higher-level accelerations on the open machines: for `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`, accelerating full sweeps across repeated `10` runs gives a simulator that runs more than 10^93,000× faster than an optimized C raw simulator over 1.25 seconds of CPU time.

## Contents

This directory holds **`15` potential cryptids** (`BB(6)` hard holdouts, all novel reductions) whose blank-tape trajectories enter closed dynamic schemas over partitioned half-tapes (`IsClosedSegmentedSystem`, `IsSegmentedCryptid`) composed of register, word-run, finite-word, and bounded gadget (`w.length ≤ 16`) regions defined in [`BusyBeaver/Defs/Segmented.lean`](../../../Defs/Segmented.lean). All `15` modules export both their concrete `is_closed_segmented_system` theorem and `is_segmented_cryptid`.

## Machines (15 Total: 0 Wiki, 15 Ours)

| Machine (`bbchallenge` RLE) | Origin | Proved Properties | Notes | Lean 4 Proof |
| :--- | :--- | :--- | :--- | :--- |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LAHHH.lean`](./M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LAHHH.lean) |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LCHHH.lean`](./M_1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LCHHH.lean) |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_HHH0LC.lean`](./M_1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_HHH0LC.lean) |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RA_0LC0RE_1LE1LD_0LEHHH_1LF0LC_1RA1LE.lean`](./M_1RB0RA_0LC0RE_1LE1LD_0LEHHH_1LF0LC_1RA1LE.lean) |
| `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RA_0LC0RF_0LB1RD_1LEHHH_1RA0LF_1LE0RC.lean`](./M_1RB0RA_0LC0RF_0LB1RD_1LEHHH_1RA0LF_1LE0RC.lean) |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_HHH0LB.lean`](./M_1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_HHH0LB.lean) |
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RAHHH.lean`](./M_1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RAHHH.lean) |
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RE_1RCHHH_0RD0RC_1LE1LF_1LD1RA_1RC0LF.lean`](./M_1RB0RE_1RCHHH_0RD0RC_1LE1LF_1LD1RA_1RC0LF.lean) |
| `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RF_1LCHHH_1LF1LD_1RE0LD_0RC0RE_1LC1RA.lean`](./M_1RB0RF_1LCHHH_1LF1LD_1RE0LD_0RC0RE_1LC1RA.lean) |
| `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB0RF_1LCHHH_1RD0LC_0RE0RD_1LF1LC_1LE1RA.lean`](./M_1RB0RF_1LCHHH_1RD0LC_0RE0RD_1LF1LC_1LE1RA.lean) |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE.lean`](./M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE.lean) |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RBHHH.lean`](./M_1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RBHHH.lean) |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD.lean`](./M_1RBHHH_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD.lean) |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE.lean`](./M_1RBHHH_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE.lean) |
| `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` | Ours (Novel) | `IsClosedSegmentedSystem`, `IsSegmentedCryptid` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE.lean`](./M_1RBHHH_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE.lean) |
