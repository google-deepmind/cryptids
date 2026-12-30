# Stack Reductions (`StackReduction/`)

Fixed-arity reductions have the same number of blocks from start to finish. Many machines are not like that, and their number of blocks grows with time: this is the case for stack reductions.

The main example is [`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`](./M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF.lean), which we will use as a guiding example to explain what a stack reduction is and how it can be found.

If we run `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` from a blank tape, we observe that one shape of configuration keeps coming back:
```
step       34:   0^inf 1 0 1^4 C> 0 1 0^inf
step       84:   0^inf 1 0 1^4 0 1^2 C> 0 1 0^inf
step     2504:   0^inf 1^12 0 1 C> 0 1^13 0 1^8 0 1^6 0 1^4 0 1^2 0^inf
```

The tape is always blocks of `1`s separated by single `0`s, with the head in state C on one of the separating `0`s. The number of blocks changes, so a fixed number of integers cannot describe it. Let's denote it by:
```
C([x1, ..., xm], [y1, ..., yn]) = 0^inf 1^x1 0 ... 0 1^xm C> 0 1^y1 0 ... 0 1^yn 0^inf
```

If we watch closely, we find more and more instances of `C(L, R)`:
```
step        8:   0^inf 1^3 C> 0 1 0^inf = C([3], [1])
step       19:   0^inf 1 0 1 C> 0 1^2 0^inf = C([1, 1], [2])
step       34:   0^inf 1 0 1^4 C> 0 1 0^inf = C([1, 4], [1])
step       47:   0^inf 1^2 0 1^2 C> 0 1^2 0^inf = C([2, 2], [2])
step       55:   0^inf 1^3 C> 0 1 0 1^2 0^inf = C([3], [1, 2])
step       66:   0^inf 1 0 1 C> 0 1^2 0 1^2 0^inf = C([1, 1], [2, 2])
step       84:   0^inf 1 0 1^4 0 1^2 C> 0 1 0^inf = C([1, 4, 2], [1])
step       92:   0^inf 1 0 1^5 C> 0 1 0 1 0^inf = C([1, 5], [1, 1])
```

Compared to fixed-arity reductions, we now have two things to keep track of: the lengths of the blocks, as with `a` and `b`, but also the number of blocks, which is new. Despite this, we can show the same three things:
1. The machine reaches an instance of `C(L, R)`: here, it reaches `C([3], [1])` in 8 steps.
2. Once the machine reaches one instance of `C(L, R)`, it will necessarily either reach a new instance of `C(L, R)` or halt: in other words, the family of configurations `C(L, R)` is closed.
3. To determine the next instance `C(L', R')` from `C(L, R)`, there exist simple rules:
```
Start: C([3], [1])
C([L, b, x + 2], [y, R]) -> C([L, b + 1, x], [y + 1, R])        if x >= 1
C([L, b, 2],     [y, R]) -> C([L, b + 1],    [1, y, R])
C([L, b, 1],     [y, R]) -> C([L, b, y + 2, R], [1])
C([1],           [y, R]) -> halt
```

Here `L` and `R` stand for the remaining blocks, possibly none. In the first two rules only, if there is no block `b`, then `b + 1` is a new block of length 1. The third rule requires a preceding block `b`. When the left stack consists only of `[1]`, the fourth rule applies and the machine halts.

Once these three facts are proved, we can forget the machine entirely! Its halting problem is strictly equivalent to the halting problem of the `C([3], [1])` trajectory in this system of rules.

The rules only look at the blocks next to the head: they take from the nearest block, give to its neighbours, add or remove a block, and occasionally move all the blocks of one side to the other side. This is why each list is called a stack: like a stack of plates, the machine only ever touches the top.

`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` is just one example: more than 20 BB(6) holdouts have been reduced to a problem of this kind, including machines previously studied by the community such as [`1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB`](./M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB.lean) ([bbchallenge Wiki](https://wiki.bbchallenge.org/wiki/1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB)). Note that for more than 10 of these machines, our Lean proof (`HasStackReduction`) only checks steps 1 and 2 (that the tape stays in the stack family), while explicit transition rules (step 3) are proved in our acceleration and halting/non-halting proofs. In `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`, the blocks are made of `1`s and are always separated by a single `0`. Other stack reductions swap the roles of `0` and `1`, use longer separators such as `00`, or mix a few separator lengths. In general, the formal definition allows one symbol to repeat arbitrarily many times while restricting the separator to finitely many lengths (at most 4). This restriction is essential: if all symbols could have arbitrary run lengths, then *any* tape could be written as a stack of alternating runs, and the definition would trivially hold for every Turing machine.

Stack reductions have enabled us to prove the halting or non-halting of previously open machines, such as [`1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_---0RA`](../../Halt/M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.lean) (halting) and [`1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LB---`](../../NonHalt/M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.lean) (non-halting). For example, for [`1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_---0RA`](../../Halt/M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.lean), each configuration at the right edge of the tape is a single stack of `0`-separated blocks of `1`s. After more than 11,000 accelerated steps (already past 10^33 raw Turing machine steps), the stack reaches the following shape, listed from the head outwards:
```
[1, 6, 6,  5, ..., 5,  3,  5, ..., 5,  3,  5, ..., 5,  ...]
            a0 times        a1 times        a2 times
```
with `a0 = 156,691`, `a1 = 3,931,792`, and `a2 = 19,317,108`. The proof shows that each cycle on this shape subtracts `9` from `a0` and `28` from `a1`. Running `17,410` cycles drains `a0` down to `1`, and two intermediate steps then switch the prefix `[1, 6, 6]` to `[1, 4]`, leaving `a1 = 3,444,302` entries equal to `5` in front. On this new shape, each cycle subtracts `9` from `a1`, so `382,700` cycles drain it down to `2`, at which point the machine directly hits its halting transition (well past 10^80 raw steps).

## Contents

This directory collects **`143` stacked `BB(6)` holdout machines** (`20` Wiki / Community and `123` Ours): `133` structural two-sided digit-stack reductions (`HasStackReduction`: `13` initial, `32` flagship and Wiki reductions added in Part 1, `8` legacy `IsStackCryptid` proofs upgraded to `HasStackReduction` in Part 2 while retaining backward-compatible `IsStackCryptid` corollaries, `18` bounded-digit stack counters added in Part 2, `33` interleaved multi-separator pair-stack reductions added in Part 3, and the final `33` pair-stack reductions added in Part 4, less `4` pair-stack machines since resolved as `IsNotHalt` in [`NonHalt/`](../../NonHalt/)) and `10` open stacked acceleration problems (`IsValidAcceleration`, `4` with `HighLevelState`, including the `3`-machine isomorphic `1RB1RF_1RC0LD_...` family from the `open_ended` frontier). Together with the `10` active stacked holdouts in [`OdometerReduction/`](../OdometerReduction/README.md) (`6`) and [`TransducerReduction/`](../TransducerReduction/README.md) (`4`), **all `150` of the `150` active two-sided stack holdouts plus `3` previously `open_ended` two-sided stack holdouts are represented**.

## Highlighted Families Added in Sync Part 1 (`32` Flagship & Wiki Machines)

In addition to the `28` initial stack reductions (including the `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` guiding example above), this directory was expanded in four themed parts across the full `154`-machine `HasStackReduction` catalog:

- **Remaining Community Wiki Pair-Stacks (`8` machines):** [`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`](./M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB.lean) runs an asymmetric `(1, 2)`-separator stack (single-`0` separators on the left, `1 + (b mod 2)` zeros on the right) across modes `EL`, `AL0`, `AL1`, `AL2`, while [`1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`](./M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB.lean) (and E1 siblings `1RB0LE_1RC1RB_...`, `1RB1RC_1RC1RB_...`) and four E1 siblings of `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` (`1RB0RE_1RC0RC_...`, `1RB0RB_1LC---_...`, `1RB0LF_1RC1RB_...`, `1RB1RA_1RC0RF_...`) formalize the remaining Wiki `BR`/`FL`/`AL`/`CR` pair-stack classes.
- **2nd-Order Stride-`k` Digit-Stacks (`4` new machines):** [`1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`](./M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC.lean), [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`](./M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB.lean) (with E1 sibling [`1RB0LB_1LC1RE_...`](./M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC.lean)), and [`1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`](./M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC.lean) operate on single-zero-separated `1`-run digit stacks whose sweeps advance in fixed modular strides with 1-step closed mode invariants.
- **2-Adic Halving Towers (`12` new machines):** Diverse multi-scale halving systems: dual `encUnary` stacks [`1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`](./M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB.lean) and [`1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD`](./M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD.lean) (whose `weightS` mod-4 growth laws exclude stack-exhaustion halts); two mirrored `5`-mode `(4, 1)`-separator pair-stack families anchored at [`1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`](./M_1RBHHH_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE.lean) and [`1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`](./M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH.lean); the dual-polarity `{1, 2, 3}` / `{1, 2}` zero-run stack [`1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`](./M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA.lean); asymmetric `(1, 2)` stack [`1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA`](./M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA.lean); and parity-peeling towers [`1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`](./M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC.lean) and [`1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE`](./M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE.lean).
- **Quadratic / Exponential Stack-Ladders (`8` new machines):** Stacked ladder cascades including [`1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`](./M_1RB0LF_0LC1LB_0RD1LA_1RE0RA_HHH1RD_1RC1LF.lean) (protected by the odd-bottom-sentinel shield `HasOddSentinel`), [`1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`](./M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB.lean) (asymmetric `(1, 2)` stack over single-`1` vs multi-`1` block collapses), [`1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`](./M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA.lean) (& twin), [`1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`](./M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC.lean) (& twin), [`1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`](./M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF.lean), and [`1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`](./M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB.lean).

## Highlighted Families Added in Sync Part 2 (`18` Bounded-Digit Counters & `8` Upgraded Odometers)

Part 2 adds all `18` remaining **Unary-Binary Bounded Stack Counter** reductions and upgrades all `8` legacy `IsStackCryptid` files to full `HasStackReduction` (while retaining backward-compatible `is_stack_cryptid` corollaries):

- **Base-4 Separator Odometer Twins (`2` machines):** [`1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`](./M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD.lean) and mirror [`1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE`](./M_1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_HHH1LE.lean) implement a Base-4 Separator Odometer over block patterns $q_i \in \lbrace [0], [2], [0, 2], [3] \rbrace$ with a certified $4^{m+1}$-sweep era map $[a_0, \dots, a_m] \mapsto [a_0 - 9, a_1 - 24, \dots, a_m - 6 \cdot 4^m, 6 \cdot 4^{m+1} + 3]$ via buffered carry propagation (`odom_full_cycle_buffered`).
- **Complete Euclidean Carry & Singleton Halving Cascades (`2` machines):** [`1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`](./M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH.lean) runs a fixed `00`-separator counter sweep featuring Euclidean parity splitting (`Nat.div_add_mod d 2`), an unbounded $k$-level odd carry cascade (`odd_cascade_B1`), complete even turnaround (`even_turnaround_B1`), and the step-closed invariant `ValidStack451`. Meanwhile, [`1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB`](./M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB.lean) (`000` separator, `sepR = 3`) decomposes into stride-2 countdowns, 1-pass affine list reversal (`drainRight`), and a singleton halving cascade $[2k + 4] \mapsto [k]$.
- **`MItem` DFA Stack Counters & Mixed-Separator Drains (`14` machines):** Large 5/6-mode bounded-digit (`d <= 9`) `MItem` DFA counter twins [`1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`](./M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1RE0RF_1RA0LF.lean) and [`1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`](./M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF.lean) combine multi-step sweeps with base-3 DFA valuations (`pow3 k * val M`), alongside 4/5-mode bounded counters [`1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`](./M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC.lean) and [`1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`](./M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD.lean), mixed `(2, 3)` counters [`1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`](./M_1RB1RE_1LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA.lean) and [`1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`](./M_1RB0RF_0LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA.lean), 1-step mod-4 drain twins [`1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`](./M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_1LC0LF_0RC1LC.lean) and [`1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`](./M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB.lean), symmetric `(2, 2)` counter [`1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`](./M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA.lean), mod-4 `BR` peel counter [`1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`](./M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA.lean), `(1, 2)` sweep counter [`1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB`](./M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB.lean), and 2-mode (`d <= 5`) stack odometers [`1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`](./M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.lean), [`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`](./M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.lean), and [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`](./M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.lean).
- **8-Machine Legacy Multi-Layer Odometer Upgrade (`8` machines):** [`1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---`](./M_1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RBHHH.lean) and its seven `1RB0LE_1LC0RE_...` companions (including the [BMO Problem 11](../../Hardness.lean) base-3 odometer family) are upgraded from `IsStackCryptid` to full `HasStackReduction` (explicit non-trivial multi-block blank-tape reachability and `stack_transfer`), while retaining backward-compatible `is_stack_cryptid` theorems.

## Highlighted Families Added in Sync Part 3 (`33` Interleaved Multi-Separator Pair-Stacks)

Part 3 adds the first `33` non-Wiki **Interleaved Multi-Separator Pair-Stack** reductions (primary anchors, distinct proof architectures, and direct twins), reusing the existing shared bounded run-window library [`BusyBeaver/Calculi/RunWin.lean`](../../../Calculi/RunWin.lean):

- **Shared `RunWin` Bounded Run-Window Pair-Stacks (`2` machines):** [`1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`](./M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD.lean) (`6` modes) and [`1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`](./M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC.lean) (`5` modes `LC, ZB, ZD, RB, RD`) run asymmetric `(2, 1)`-separator stacks whose local excursions are discharged via the shared bounded run-window evaluator in [`Calculi/RunWin.lean`](../../../Calculi/RunWin.lean).
- **Balanced Lookup-Tree & Well-Founded Termination Anchors (`5` machines):** [`1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`](./M_1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0REHHH.lean) closes a `2`-mode `(3, 3)` zero-digit pair-stack via balanced `Nat.ble` exit lookup trees (`decide +kernel`), the `No1111` invariant, and `c11` defect potential; [`1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`](./M_1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LAHHH.lean) and its mirrored `TableIso` conjugate [`1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`](./M_1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RDHHH.lean) prove `3`-mode `(3, 2)` / `(2, 3)` closure via 40 kernel-checked rule families; [`1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`](./M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH.lean) closes a `5`-mode `(1, 3)` nested `BR0` token loop using the well-founded prefix-decrement rank `ChargeLt` on `chargesU`; and [`1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`](./M_1RB1RF_0RC0LE_1RD0RF_1LBHHH_1LB1LE_1RA0LC.lean) (`4` modes `BL, BB, AR, AB`) terminates its multi-pass intermediate `MItem` transducer via a conserved slot budget (`slotsL_rec + slotsM`) and reverse-lexicographic rank `lexVal`.
- **Modular Residue Shields, Buried-`000` Turnarounds & Zero-Digit Families (`26` machines):** Highlights include [`1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`](./M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF.lean) (`b % 4` shield + mod-3 countdown), [`1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`](./M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA.lean) (buried-`000` `V6` walk automaton), [`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`](./M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD.lean) (`6`-mode zero-digit `(2, 3)` stack anchor), zero-digit `(3, 1)` E1 pair [`1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`](./M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH.lean) & [`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`](./M_1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RAHHH.lean), `(1, 4)` E1 pair [`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`](./M_1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LAHHH.lean) & [`1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`](./M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE.lean), zero-digit `MA/MAt/MFR/MD` twins [`1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---`](./M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH.lean) & [`1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`](./M_1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RAHHH.lean), and compact asymmetric/symmetric pair-stack sweeps listed in the table below.

## Highlighted Families Added in Sync Part 4 (`33` Pair-Stack Clusters & Sibling Clouds)

Part 4 adds the final `33` non-Wiki **Interleaved Multi-Separator Pair-Stack** reductions, completing the full `144`-file `StackReduction/` catalog (`154 / 154` active two-sided stack holdouts together with the `10` active holdouts in `OdometerReduction/` and `TransducerReduction/`):

- **12-Machine `(3, 3)` Zero-Digit Lookup-Tree Super-Family (`12` machines):** Three E1 equivalence clusters (`dSym = 0, sSym = 1`, `encLeftParam 0 1 1 1 1 3`) certified via balanced `Nat.ble` lookup trees: the `5`-machine 2-mode (`mC, mD`) cluster anchored at [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`](./M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LAHHH.lean), the `4`-machine 1-mode (`mC`) cluster anchored at [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`](./M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LAHHH.lean), and the `3`-machine 1-mode (`mC`) cluster anchored at [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`](./M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LAHHH.lean).
- **Single-Separator `(1, 1)` Stride-2/4 Drain Quad (`4` machines):** [`1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`](./M_1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LDHHH.lean) and its three E1 siblings (`1RB0LD_1RC1RE_...`, `1RB0RE_1LC0RE_...`, `1RB1RE_1LC0LD_...`), sharing inductive stride-2 and stride-4 token-drain contractions (`tok_ER0_add2_drain`, `tok_CL_11_drain`).
- **E1 Siblings Completing Part 3 Anchors (`8` machines):** Two mirrored `Nat.ble` lookup-tree siblings completing `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` ([`1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`](./M_1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LAHHH.lean), [`1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---`](./M_1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RCHHH.lean)); two slot-budget/`lexVal` siblings completing `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` ([`1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`](./M_1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RBHHH.lean), [`1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE`](./M_1RB0RE_1LCHHH_0RA0LD_1LC1LD_1RF0LA_1RC1RE.lean)); and mirrored/direct E1 companions for `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` (`1RB0RE_1LC0RA_...`), `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` (`1RB1RF_1RC0RF_...`), `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` (`1RB0RB_0LC0RA_...`), and `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (`1RB1RD_1LC0LC_...`).
- **Remaining E1 Pairs, Sister-Class Siblings & Singleton (`9` machines):** Stride-3 zero-digit pair [`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`](./M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA.lean) & [`1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`](./M_1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_HHH1RA.lean); `(2, 2)` zero-digit pair [`1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`](./M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC.lean) & [`1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`](./M_1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LAHHH_1RF0LD.lean) (E1 siblings of `TransducerReduction/` `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`); `(2, 1)` pair [`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`](./M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA.lean) & [`1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---`](./M_1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RCHHH.lean); `(1, 2)` pair-stacks [`1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`](./M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD.lean) and [`1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`](./M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH.lean); and singleton [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC`](./M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH0RC.lean).

## Machines (143 Total: 20 Wiki / Community, 123 Ours)

| Machine (`bbchallenge` RLE) | Origin | Proved Properties | State Space / Notes | Lean 4 Proof |
| :--- | :--- | :--- | :--- | :--- |
| `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF) | [`M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.lean`](./M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.lean) |
| `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB) | [`M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB.lean`](./M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB.lean) |
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA) | [`M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA.lean`](./M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA.lean) |
| `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---) (redirects to `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`: the same table restarted from its state `C`) | [`M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH.lean`](./M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH.lean) |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---) (redirects to `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`: the same table restarted from its state `D`, mirrored) | [`M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH.lean`](./M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH.lean) |
| `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---) (redirects to `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`: the same table restarted from its state `E`) | [`M_1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RDHHH.lean`](./M_1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RDHHH.lean) |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB) | [`M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.lean`](./M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.lean) |
| `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF) | [`M_1RB0RE_0RCHHH_1LD1LE_1LE1LD_1RF0LC_1RA1RF.lean`](./M_1RB0RE_0RCHHH_1LD1LE_1LE1LD_1RF0LC_1RA1RF.lean) |
| `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD) | [`M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD.lean`](./M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD.lean) |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | Ours (Novel) | `HasStackReduction` | — (Halving Tower family, E1 sibling of `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`) | [`M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD.lean`](./M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD.lean) |
| `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` | Ours (Novel) | `HasStackReduction` | — (Interleaved multi-separator pair-stack) | [`M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA.lean`](./M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA.lean) |
| `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` | Ours (Novel) | `HasStackReduction` | — (Halving Tower family; busycoq `Eqv_Select4_E3E4.v` merges `1RB---_0RC1RF_1RD0LD_1LA1LE_0RA0LB_1RE1LC` into this class) | [`M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.lean`](./M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.lean) |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | Ours (Novel) | `HasStackReduction` | — (Halving Tower family, E3 macro twin of `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`) | [`M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF.lean`](./M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF.lean) |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | Ours (Novel) | `IsValidAcceleration` (`State`, `HighLevelState`) | $C(a, L, R) \to C_{\mathrm{HL}}(a, L) \in \mathbb{N} \times \mathbb{N}^{\ast}$ (from $C(0, [0], [1])$) | [`M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF.lean`](./M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF.lean) |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | Ours (Novel) | `IsValidAcceleration` (`State`, `HighLevelState`) | $C(a, L, R) \to C_{\mathrm{HL}}(a, L, R) \in \mathbb{N} \times \mathbb{N}^{\ast} \times \mathbb{N}^{\ast}$ (from $C(1, \varepsilon, [0, 0])$) | [`M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB.lean`](./M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB.lean) |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | Ours (Novel) | `IsValidAcceleration` (`State`, `HighLevelState`) | $C, F \to F_{\mathrm{HL}}(a, b, L, r, R)$ (from $F(1, 0, \varepsilon, 0, \varepsilon)$) | [`M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA.lean`](./M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA.lean) |
| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | Ours (Novel) | `IsValidAcceleration` (`State`, `HighLevelState`) | $D, E \to D_{\mathrm{HL}}(a, b, L) \in \mathbb{N}^2 \times \mathbb{N}^{\ast}$ (from $D(1, 0, \varepsilon, \varepsilon)$) | [`M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA.lean`](./M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA.lean) |
| `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | Ours (Novel) | `IsValidAcceleration` | $B(P, u, R) \in \mathbb{N}^{\ast} \times \mathbb{N} \times \mathbb{N}^{\ast}$ (from $B(\varepsilon, 0, \varepsilon)$) | [`M_1RB1LA_1LC0RE_HHH0LD_1RE0LF_1RA1RE_1LA0LB.lean`](./M_1RB1LA_1LC0RE_HHH0LD_1RE0LF_1RA1RE_1LA0LB.lean) |
| `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB` | Ours (Novel) | `IsValidAcceleration` (`State`, `HighLevelState`) | $C(a, L, R) \to C_{\mathrm{HL}}(a, L) \in \mathbb{N} \times \mathbb{N}^{\ast}$ (from $C(3, [0], \varepsilon)$) | [`M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB.lean`](./M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB.lean) |
| `1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA` | Ours (Novel) | `IsValidAcceleration` | $C_R(a, b, L, d, R)$ (from $C_R(0, 0, \varepsilon, 0, \varepsilon)$) | [`M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA.lean`](./M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA.lean) |
| `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` | Community (Novel) | `IsValidAcceleration`, 3 halting families | 4-mode `LD`/`D0`/`A`/`F` two-sided `(1^a 0, (001)^k 0 1^s)` stack (from $A(\varepsilon, \varepsilon)$, 0 steps); closes `open_ended` frontier class | [`M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.lean`](./M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.lean) |
| `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` | Community (Novel) | `IsValidAcceleration` | E1 sibling of `1RB1RF_1RC0LD_...` restarted from state `D` (from $D_0(\varepsilon, \varepsilon)$, 0 steps); closes `open_ended` frontier class | [`M_1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RDHHH.lean`](./M_1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RDHHH.lean) |
| `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` | Community (Novel) | `IsValidAcceleration` | E1 mirrored sibling of `1RB1RF_1RC0LD_...` restarted from state `C` (from $A([2], \varepsilon)$, 3 steps); closes `open_ended` frontier class | [`M_1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LBHHH.lean`](./M_1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LBHHH.lean) |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | Ours (Novel) | `HasStackReduction` | Single-mode `M0` `(4, 4)` multi-layer stack (upgraded from legacy `IsStackCryptid`) | [`M_1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RBHHH.lean`](./M_1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RBHHH.lean) |
| `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` | Ours (Novel) | `HasStackReduction` | Single-mode `M0` `(4, 4)` multi-layer stack (upgraded from legacy `IsStackCryptid`) | [`M_1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0REHHH.lean`](./M_1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0REHHH.lean) |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` | Ours (Novel) | `HasStackReduction` | Single-mode `M0` `(4, 4)` multi-layer stack (upgraded from legacy `IsStackCryptid`) | [`M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LBHHH.lean`](./M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LBHHH.lean) |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | Ours (Novel) | `HasStackReduction` | Single-mode `M0` `(4, 4)` multi-layer stack (upgraded from legacy `IsStackCryptid`) | [`M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LEHHH.lean`](./M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LEHHH.lean) |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` | Ours (Novel) | `HasStackReduction` | Single-mode `M0` `(4, 4)` multi-layer stack (upgraded from legacy `IsStackCryptid`) | [`M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LAHHH.lean`](./M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LAHHH.lean) |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` | Ours (Novel) | `HasStackReduction` | Single-mode `M0` `(4, 4)` multi-layer stack (upgraded from legacy `IsStackCryptid`) | [`M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LCHHH.lean`](./M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LCHHH.lean) |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` | Ours (Novel) | `HasStackReduction` | Single-mode `M0` `(4, 4)` multi-layer stack (upgraded from legacy `IsStackCryptid`) | [`M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LAHHH.lean`](./M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LAHHH.lean) |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` | Ours (Novel) | `HasStackReduction` | Single-mode `M0` `(4, 4)` multi-layer stack (upgraded from legacy `IsStackCryptid`) | [`M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LEHHH.lean`](./M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LEHHH.lean) |
| `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF) (E1 sibling of `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`; redirects to `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`) | [`M_1RB0LE_1RC1RB_1RD0RA_0REHHH_1LF1LA_1LA1LF.lean`](./M_1RB0LE_1RC1RB_1RD0RA_0REHHH_1LF1LA_1LA1LF.lean) |
| `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA) (E1 sibling / Wiki redirect to `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`; 4-mode `BR`/`FL`/`AL`/`CR`) | [`M_1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LFHHH_0LD1LA.lean`](./M_1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LFHHH_0LD1LA.lean) |
| `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD) (E1 sibling / Wiki redirect to `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`; 4-mode `BR`/`FL`/`AL`/`CR`) | [`M_1RB0RB_1LCHHH_0LA1LD_1RE0LC_1RF1RE_1RA0RD.lean`](./M_1RB0RB_1LCHHH_0LA1LD_1RE0LC_1RF1RE_1RA0RD.lean) |
| `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF) (E1 sibling / Wiki redirect to `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`; 4-mode `BR`/`FL`/`AL`/`CR`) | [`M_1RB0RE_1RC0RC_1LDHHH_0LB1LE_1RF0LD_1RA1RF.lean`](./M_1RB0RE_1RC0RC_1LDHHH_0LB1LE_1RF0LD_1RA1RF.lean) |
| `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` | Wiki | `HasStackReduction` | [Wiki (`User:RobinCodes/Next_Steps`)](https://wiki.bbchallenge.org/wiki/User:RobinCodes/Next_Steps); asymmetric `(1, 2)` pair-stack (`EL`, `AL0`, `AL1`, `AL2`) | [`M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB.lean`](./M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB.lean) |
| `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB) (redirects to `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`); 4-mode `BR`/`FL`/`AL`/`CR` pair-stack (`AllZeroSep`) | [`M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB.lean`](./M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB.lean) |
| `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE) (E1 sibling / Wiki redirect to `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`; 4-mode `BR`/`FL`/`AL`/`CR`) | [`M_1RB1RA_1RC0RF_1RD0RD_1LEHHH_0LC1LF_1RA0LE.lean`](./M_1RB1RA_1RC0RF_1RD0RD_1LEHHH_0LC1LF_1RA0LE.lean) |
| `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | Wiki | `HasStackReduction` | [Wiki](https://wiki.bbchallenge.org/wiki/1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---) (E1 sibling of `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`; redirects to `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`) | [`M_1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LAHHH.lean`](./M_1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LAHHH.lean) |
| `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: `mCR0`–`mCR4`; E1 sibling of `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`) | [`M_1RBHHH_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE.lean`](./M_1RBHHH_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE.lean) |
| `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: 5-mode `(4, 1)` pair-stack `mCR0`–`mCR4`) | [`M_1RBHHH_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE.lean`](./M_1RBHHH_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE.lean) |
| `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: `DR`, `FL`, `DB`; parity-peel drain) | [`M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC.lean`](./M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC.lean) |
| `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: dual-polarity `{1,2,3}`/`{1,2}` `0`-run stack `MA`, `MF`, `MD`) | [`M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA.lean`](./M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA.lean) |
| `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` | Ours (Novel) | `HasStackReduction` | 2nd-Order Stride-k Digit-Stack (`B1`, `E1`, `E0`, `C1`; E1 sibling of `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`) | [`M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC.lean`](./M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC.lean) |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: `encUnary` (`mode0`, `modeD0`, `modeD1`), `+4 mod 4` weight shield) | [`M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB.lean`](./M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB.lean) |
| `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: 5-mode `(1, 4)` pair-stack `mCR0`–`mCR4`) | [`M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH.lean`](./M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH.lean) |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | Ours (Novel) | `HasStackReduction` | Quadratic / Exponential Stack-Ladder (`BL`, `AL`, `DL`, `DR`; `HasOddSentinel` shield) | [`M_1RB0LF_0LC1LB_0RD1LA_1RE0RA_HHH1RD_1RC1LF.lean`](./M_1RB0LF_0LC1LB_0RD1LA_1RE0RA_HHH1RD_1RC1LF.lean) |
| `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` | Ours (Novel) | `HasStackReduction` | Quadratic / Exponential Stack-Ladder (`A`, `B`, `D`, `F`) | [`M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB.lean`](./M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB.lean) |
| `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` | Ours (Novel) | `HasStackReduction` | 2nd-Order Stride-k Digit-Stack (`A`, `B`, `CR`, `F`) | [`M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC.lean`](./M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC.lean) |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | Ours (Novel) | `HasStackReduction` | Quadratic / Exponential Stack-Ladder (`BR`, `FL`, `AR`, `FL_0`) | [`M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF.lean`](./M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF.lean) |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | Ours (Novel) | `HasStackReduction` | Quadratic / Exponential Stack-Ladder (`AR`, `B`, `BL`, `CL`, `F`) | [`M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC.lean`](./M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC.lean) |
| `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: `mCR0`–`mCR4`; E1 sibling of `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`) | [`M_1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LDHHH.lean`](./M_1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LDHHH.lean) |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | Ours (Novel) | `HasStackReduction` | 2nd-Order Stride-k Digit-Stack (`BR`, `D`, `AR`, `B`) | [`M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC.lean`](./M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC.lean) |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | Ours (Novel) | `HasStackReduction` | Quadratic / Exponential Stack-Ladder (`A`, `B`, `C`, `E`) | [`M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA.lean`](./M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA.lean) |
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | Ours (Novel) | `HasStackReduction` | Quadratic / Exponential Stack-Ladder (`B`, `C`, `D`, `E`; E1 sibling of `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`) | [`M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD.lean`](./M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD.lean) |
| `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` | Ours (Novel) | `HasStackReduction` | Quadratic / Exponential Stack-Ladder (5-mode asymmetric `(1, 2)` stack `BR`, `D0`, `CL`, `AL`, `C0`) | [`M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB.lean`](./M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB.lean) |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` | Ours (Novel) | `HasStackReduction` | 2nd-Order Stride-k Digit-Stack (6 modes `A`–`E`, `BR`; mod-3/mod-2 sweeps) | [`M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB.lean`](./M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB.lean) |
| `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: `mCR0`–`mCR4`; E1 sibling of `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`) | [`M_1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LBHHH.lean`](./M_1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LBHHH.lean) |
| `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: `modeC`, `modeD`, `modeE`) | [`M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE.lean`](./M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE.lean) |
| `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: 2-mode asymmetric `(1, 2)` stack `BR`, `C`) | [`M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA.lean`](./M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA.lean) |
| `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: `mCR0`–`mCR4`; E1 sibling of `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`) | [`M_1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LDHHH.lean`](./M_1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LDHHH.lean) |
| `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` | Ours (Novel) | `HasStackReduction` | Halving Tower (2-Adic Stack: `encUnary` (`mode0`, `modeD`, `mode4`), mod-4 weight shield) | [`M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD.lean`](./M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD.lean) |
| `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | Ours (Novel) | `HasStackReduction` | Quadratic / Exponential Stack-Ladder (`A`, `AR`, `B`, `C`, `CR`; E1 sibling of `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`) | [`M_1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_HHH1RC.lean`](./M_1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_HHH1RC.lean) |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (5-mode `MItem` DFA stack counter with base-3 valuation `pow3`; twin of `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`) | [`M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF.lean`](./M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF.lean) |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (6-mode `d <= 9` `MItem` DFA stack counter; `cfg_D1_zero_sweep`, `step_AB_ER_peel2_loop`, base-3 valuation) | [`M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1RE0RF_1RA0LF.lean`](./M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1RE0RF_1RA0LF.lean) |
| `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (Mixed `(1, 2)` 2-step sweep contractions `a_zero_sep1_two_steps`, `e_one_sep0_two_steps`) | [`M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB.lean`](./M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB.lean) |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (Mod-4 `BR` peel counter `rule_BR_add_four_*`, `rule_B_ones_add_two`, `rule_C_ones`) | [`M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA.lean`](./M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA.lean) |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (1-step closed mode invariant `Inv189`; mod-4 left-stack drain `cl0_mod4_step`) | [`M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_1LC0LF_0RC1LC.lean`](./M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_1LC0LF_0RC1LC.lean) |
| `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (Fixed `00` separator, Euclidean parity split `Nat.div_add_mod d 2`, unbounded `k`-level odd carry cascade `odd_cascade_B1`) | [`M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH.lean`](./M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH.lean) |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (5-mode `d <= 3` token sweeps `tok_ER_ones_sweep`, `tok_DL_peel2_loop`, `bl_peel_step`) | [`M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD.lean`](./M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD.lean) |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (Mixed `(2, 3)` `d <= 3` pair-stack counter `ar_peel_step`, `el_zero_two_steps`; sibling of `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`) | [`M_1RB0RF_0LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA.lean`](./M_1RB0RF_0LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA.lean) |
| `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (Mirror of `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`; 1-step `Inv419` & mod-4 right drain `br0_mod4_step`) | [`M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB.lean`](./M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB.lean) |
| `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (Fixed `000` separator `sepR = 3`; stride-2 countdown, 1-pass affine list reversal `drainRight`, singleton halving `[2k + 4] |-> [k]`) | [`M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB.lean`](./M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB.lean) |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (Symmetric `(2, 2)` `d <= 7` pair-stack counter `al_n_n_ge1_s0_step`, `cb_n_n_al_ge2_s0_two_steps`) | [`M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA.lean`](./M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA.lean) |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (2-mode `d <= 5` stack odometer `peel_D_even`, `drain_D_zeros`; E1 sibling of `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`) | [`M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.lean`](./M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.lean) |
| `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (2-mode `d <= 5` stack odometer; E1 sibling of `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`) | [`M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.lean`](./M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.lean) |
| `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | Ours (Novel) | `HasStackReduction` | Base-4 Separator Odometer (Mirror of `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`; 4^(m+1)-sweep buffered carry `odom_full_cycle_buffered`) | [`M_1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_HHH1LE.lean`](./M_1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_HHH1LE.lean) |
| `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | Ours (Novel) | `HasStackReduction` | Base-4 Separator Odometer (`q_i in {[0], [2], [0,2], [3]}`; 4^(m+1)-sweep era map via `odom_full_cycle_buffered`) | [`M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD.lean`](./M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD.lean) |
| `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (4-mode `d <= 6` stack counter `sweep_AR1_cons`, `peel_EL1_even`, `drain_FL1_ones`) | [`M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC.lean`](./M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC.lean) |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (Mixed `(2, 3)` pair-stack contractions `d0_el_zero_two_steps`, `dl_e0_nil_two_steps`, `el_zero_two_steps`) | [`M_1RB1RE_1LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA.lean`](./M_1RB1RE_1LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA.lean) |
| `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` | Ours (Novel) | `HasStackReduction` | Bounded-Digit Counter (2-mode `d <= 5` stack odometer `peel_D_even`, `drain_D_zeros`, `drain_D_aux_zeros`) | [`M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.lean`](./M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.lean) |
| `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (5-mode `LC, ZB, ZD, RB, RD` `(2, 1)` pair-stack (`dSym = 1`; shared `BusyBeaver.RunWin` engine)) | [`M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC.lean`](./M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC.lean) |
| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `B0, C0, D0, BL, CL, CR` `(2, 2)` pair-stack (`dSym = 1`)) | [`M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA.lean`](./M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA.lean) |
| `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `(1, 2)` pair-stack (`dSym = 1`; twin of `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`)) | [`M_1RBHHH_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB.lean`](./M_1RBHHH_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB.lean) |
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (3-mode `(2, 3)` pair-stack (`dSym = 1`; mirrored `TableIso` conjugate of `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`)) | [`M_1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RDHHH.lean`](./M_1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RDHHH.lean) |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (5-mode `(1, 2)` pair-stack (`dSym = 1`; buried-`000` `V6` walk automaton turnaround)) | [`M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA.lean`](./M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA.lean) |
| `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (5-mode `DR_n_n, DL_n_10, C0_0_0, CR_n_n, ...` `(3, 1)` pair-stack (`dSym = 1`; mod-3 sweeps)) | [`M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD.lean`](./M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD.lean) |
| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (5-mode `CR_n_n, EL_00_0, BL_n_n, EL_0_n, AR_n_n` `(1, 4)` pair-stack (`dSym = 1`; E1 anchor)) | [`M_1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LAHHH.lean`](./M_1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LAHHH.lean) |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `(1, 2)` left-sweep pair-stack (`dSym = 1`)) | [`M_1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_HHH1LA.lean`](./M_1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_HHH1LA.lean) |
| `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `mB, mC` `(3, 3)` pair-stack (`dSym = 0`; `Nat.ble` lookup trees via `decide +kernel`; E1 anchor)) | [`M_1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0REHHH.lean`](./M_1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0REHHH.lean) |
| `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (3-mode `AL, BR, DR` `(2, 1)` pair-stack (`dSym = 1`; multi-block zero-walk contractions)) | [`M_1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RFHHH_1LA0LB.lean`](./M_1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RFHHH_1LA0LB.lean) |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (3-mode `BR_n_n, AL_n_n, DL_n_0` `(3, 2)` pair-stack (`dSym = 1`; 40 kernel-checked rule families)) | [`M_1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LAHHH.lean`](./M_1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LAHHH.lean) |
| `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `(2, 3)` zero-digit pair-stack (`dSym = 0`; `drain_br_B_t1`; E1 anchor)) | [`M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD.lean`](./M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD.lean) |
| `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (5-mode `MA, MAt, MFR, MD, MBL` `(3, 2)` pair-stack (`dSym = 0`; twin of `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`)) | [`M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH.lean`](./M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH.lean) |
| `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (4-mode `MA, MAt, MFR, MD` `(3, 2)` pair-stack (`dSym = 0`; twin of `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---`)) | [`M_1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RAHHH.lean`](./M_1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RAHHH.lean) |
| `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (4-mode `(3, 1)` pair-stack (`dSym = 0`; E1 sibling of `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`)) | [`M_1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RAHHH.lean`](./M_1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RAHHH.lean) |
| `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `(2, 2)` pair-stack (`dSym = 1`; mod-2/mod-3 sweeps)) | [`M_1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_HHH0RC.lean`](./M_1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_HHH0RC.lean) |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (4-mode `(3, 2)` pair-stack (`dSym = 1`; mod-3 sweeps)) | [`M_1RB1LC_1LC0RD_0LE1LA_HHH1RA_1RF0LA_0RF0RB.lean`](./M_1RB1LC_1LC0RD_0LE1LA_HHH1RA_1RF0LA_0RF0RB.lean) |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `(2, 1)` pair-stack (`dSym = 1`)) | [`M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB.lean`](./M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB.lean) |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `B, C` `(4, 1)` pair-stack (`dSym = 1`; `b % 4` residue shield + mod-3 countdown)) | [`M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF.lean`](./M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF.lean) |
| `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (5-mode `(1, 3)` pair-stack (`dSym = 1`; well-founded prefix-decrement rank `chargesU` / `ChargeLt`)) | [`M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH.lean`](./M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH.lean) |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `(3, 2)` pair-stack (`dSym = 1`; mod-3 sweeps)) | [`M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC.lean`](./M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC.lean) |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `(2, 2)` symmetric pair-stack (`dSym = 1`)) | [`M_1RB1LF_1LC0RD_HHH1LA_0LA0RE_1LA1RA_1LB0LD.lean`](./M_1RB1LF_1LC0RD_HHH1LA_0LA0RE_1LA1RA_1LB0LD.lean) |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `(2, 1)` pair-stack (`dSym = 1`; verified via shared `BusyBeaver.RunWin` engine)) | [`M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD.lean`](./M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD.lean) |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `(1, 2)` constant-step pair-stack (`dSym = 1`)) | [`M_1RB1RA_1LC1RE_HHH0LD_1LE1LD_0RA0LF_1LF0LB.lean`](./M_1RB1RA_1LC1RE_HHH0LD_1LE1LD_0RA0LF_1LF0LB.lean) |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `(3, 1)` pair-stack (`dSym = 1`; mod-3 sweeps)) | [`M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH1RE.lean`](./M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH1RE.lean) |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `modeA, modeC` `(2, 1)` pair-stack (`dSym = 1`)) | [`M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_HHH1RD.lean`](./M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_HHH1RD.lean) |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (5-mode `(1, 4)` pair-stack (`dSym = 1`; E1 sibling of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`)) | [`M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE.lean`](./M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE.lean) |
| `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (4-mode `BL, BB, AR, AB` `(2, 1)` pair-stack (`dSym = 1`; slot budget `slotsL_rec` + reverse-lex `lexVal`; E1 anchor)) | [`M_1RB1RF_0RC0LE_1RD0RF_1LBHHH_1LB1LE_1RA0LC.lean`](./M_1RB1RF_0RC0LE_1RD0RF_1LBHHH_1LB1LE_1RA0LC.lean) |
| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `(1, 2)` pair-stack (`dSym = 1`; twin of `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`)) | [`M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH.lean`](./M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH.lean) |
| `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (4-mode `AR_n_n, CL_n_n, CL_1_n, FL_n_11` `(3, 1)` pair-stack (`dSym = 0`; E1 anchor)) | [`M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH.lean`](./M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH.lean) |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(1, 2)` pair-stack (`dSym = 1`; mirrored half-tape sweeps)) | [`M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD.lean`](./M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD.lean) |
| `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `mC, mD` `(3, 3)` pair-stack (`dSym = 0`; mirrored E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`)) | [`M_1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0REHHH.lean`](./M_1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0REHHH.lean) |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (1-mode `mC` `(3, 3)` pair-stack (`dSym = 0`; `Nat.ble` lookup trees; 4-machine E1 anchor)) | [`M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LAHHH.lean`](./M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LAHHH.lean) |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (1-mode `mC` `(3, 3)` pair-stack (`dSym = 0`; `Nat.ble` lookup trees; 3-machine E1 anchor)) | [`M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LAHHH.lean`](./M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LAHHH.lean) |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `mC, mD` `(3, 3)` pair-stack (`dSym = 0`; `Nat.ble` lookup trees via `decide +kernel`; 5-machine E1 anchor)) | [`M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LAHHH.lean`](./M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LAHHH.lean) |
| `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(1, 1)` pair-stack (`dSym = 1`; E1 sibling of `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`)) | [`M_1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RAHHH.lean`](./M_1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RAHHH.lean) |
| `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `mB, mC` `(3, 3)` pair-stack (`dSym = 0`; E1 sibling of `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`)) | [`M_1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LAHHH.lean`](./M_1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LAHHH.lean) |
| `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (1-mode `mC` `(3, 3)` pair-stack (`dSym = 0`; mirrored E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`)) | [`M_1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RDHHH.lean`](./M_1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RDHHH.lean) |
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `AR_n_n..DL_n_11` `(3, 2)` stride-3 pair-stack (`dSym = 0`; mirrored E1 sibling of `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`)) | [`M_1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_HHH1RA.lean`](./M_1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_HHH1RA.lean) |
| `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (4-mode `AR_n_n, CL_n_n, CL_1_n, FL_n_11` `(1, 3)` pair-stack (`dSym = 0`; E1 sibling of `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`)) | [`M_1RB0RB_0LC0RA_1LE1LD_0LEHHH_1LF0LC_1RA1LB.lean`](./M_1RB0RB_0LC0RA_1LE1LD_0LEHHH_1LF0LC_1RA1LB.lean) |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (1-mode `mC` `(3, 3)` pair-stack (`dSym = 0`; E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`)) | [`M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LCHHH.lean`](./M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LCHHH.lean) |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (1-mode `mC` `(3, 3)` pair-stack (`dSym = 0`; E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`)) | [`M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LCHHH.lean`](./M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LCHHH.lean) |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `mC, mD` `(3, 3)` pair-stack (`dSym = 0`; E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`)) | [`M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LCHHH.lean`](./M_1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LCHHH.lean) |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (1-mode `mC` `(3, 3)` pair-stack (`dSym = 0`; mirrored E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`)) | [`M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RBHHH.lean`](./M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RBHHH.lean) |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `mC, mD` `(3, 3)` pair-stack (`dSym = 0`; mirrored E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`)) | [`M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RBHHH.lean`](./M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RBHHH.lean) |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (1-mode `mC` `(3, 3)` pair-stack (`dSym = 0`; mirrored E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`)) | [`M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RBHHH.lean`](./M_1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RBHHH.lean) |
| `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (4-mode `BL, BB, AR, AB` `(2, 1)` pair-stack (`dSym = 1`; E1 sibling of `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`)) | [`M_1RB0RE_1LCHHH_0RA0LD_1LC1LD_1RF0LA_1RC1RE.lean`](./M_1RB0RE_1LCHHH_0RA0LD_1LC1LD_1RF0LA_1RC1RE.lean) |
| `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(4, 1)` pair-stack (`dSym = 1`; E1 sibling of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`)) | [`M_1RB0RE_1LC0RA_1LA1LD_1LAHHH_0RF0LB_0LD1RE.lean`](./M_1RB0RE_1LC0RA_1LA1LD_1LAHHH_0RF0LB_0LD1RE.lean) |
| `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(1, 1)` pair-stack (`dSym = 1`; E1 sibling of `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`)) | [`M_1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LBHHH.lean`](./M_1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LBHHH.lean) |
| `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(2, 1)` pair-stack (`dSym = 1`; E1 twin of `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---`)) | [`M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA.lean`](./M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA.lean) |
| `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(2, 1)` pair-stack (`dSym = 1`; E1 twin of `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`)) | [`M_1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RCHHH.lean`](./M_1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RCHHH.lean) |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(2, 2)` zero-digit pair-stack (`dSym = 0`; E1 sibling of `TransducerReduction/` `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`)) | [`M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC.lean`](./M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC.lean) |
| `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `mC, mD` `(3, 3)` pair-stack (`dSym = 0`; E1 sibling of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`)) | [`M_1RB1LC_1LA0RE_0LDHHH_1RE0LF_1RF0RD_1LD0LB.lean`](./M_1RB1LC_1LA0RE_0LDHHH_1RE0LF_1RF0RD_1LD0LB.lean) |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(2, 2)` zero-digit pair-stack (`dSym = 0`; E1 sibling of `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`)) | [`M_1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LAHHH_1RF0LD.lean`](./M_1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LAHHH_1RF0LD.lean) |
| `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (4-mode `BL, BB, AR, AB` `(1, 2)` pair-stack (`dSym = 1`; mirrored E1 sibling of `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`)) | [`M_1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RBHHH.lean`](./M_1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RBHHH.lean) |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(2, 1)` singleton pair-stack (`dSym = 1`)) | [`M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH0RC.lean`](./M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH0RC.lean) |
| `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(1, 1)` pair-stack (`dSym = 1`; stride-2/stride-4 token drains; 4-machine E1 anchor)) | [`M_1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LDHHH.lean`](./M_1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LDHHH.lean) |
| `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(3, 2)` pair-stack (`dSym = 0`; mirrored E1 sibling of `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`)) | [`M_1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RDHHH_0RA1RC.lean`](./M_1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RDHHH_0RA1RC.lean) |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (6-mode `AR_n_n..DL_n_11` `(3, 2)` stride-3 pair-stack (`dSym = 0`; twin of `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`)) | [`M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA.lean`](./M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA.lean) |
| `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(1, 1)` pair-stack (`dSym = 1`; E1 sibling of `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`)) | [`M_1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RCHHH.lean`](./M_1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RCHHH.lean) |
| `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (`(1, 2)` pair-stack (`dSym = 1`)) | [`M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH.lean`](./M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH.lean) |
| `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` | Ours (Novel) | `HasStackReduction` | Interleaved Pair-Stack (2-mode `mB, mC` `(3, 3)` pair-stack (`dSym = 0`; E1 sibling of `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`)) | [`M_1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RCHHH.lean`](./M_1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RCHHH.lean) |

## Lifts (43 Total: 23 `IsHalt`, 20 `IsNotHalt`)

Machines from this reduction class with resolved halting or non-halting proofs (`21` direct lifts, `22` standalone/co-occurring). Upstreamed files in [`Halt/`](../../Halt/) and [`NonHalt/`](../../NonHalt/) are self-contained; `17` multi-shard pure-kernel proofs are omitted for repository size and CI limits.

| Machine (`bbchallenge` RLE) | Outcome | Lift | Ref | Lean 4 Proof |
| :--- | :---: | :--- | :--- | :--- |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF` | `IsHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#45](https://github.com/ccz181078/busycoq/pull/45) | [`M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.lean`](../../Halt/M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.lean) |
| `1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA` | `IsHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#64](https://github.com/ccz181078/busycoq/pull/64) | [`M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.lean`](../../Halt/M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.lean) |
| `1RB0RB_1RC0RD_1LD1RC_1RF0LE_1LC1LE_---0RA` | `IsHalt` | Standalone | — | [`M_1RB0RB_1RC0RD_1LD1RC_1RF0LE_1LC1LE_HHH0RA.lean`](../../Halt/M_1RB0RB_1RC0RD_1LD1RC_1RF0LE_1LC1LE_HHH0RA.lean) |
| `1RB0RC_1RC0LD_1LD1RA_1LF0LE_---0RD_1LB0LA` | `IsHalt` | Standalone | [`busycoq`&nbsp;#35](https://github.com/ccz181078/busycoq/pull/35) | [`M_1RB0RC_1RC0LD_1LD1RA_1LF0LE_HHH0RD_1LB0LA.lean`](../../Halt/M_1RB0RC_1RC0LD_1LD1RA_1LF0LE_HHH0RD_1LB0LA.lean) |
| `1RB0RD_1LC0RA_---1RD_1RA1LE_1RC0LF_1LE0LB` | `IsHalt` | Standalone | — | [`M_1RB0RD_1LC0RA_HHH1RD_1RA1LE_1RC0LF_1LE0LB.lean`](../../Halt/M_1RB0RD_1LC0RA_HHH1RD_1RA1LE_1RC0LF_1LE0LB.lean) |
| `1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LA---` | `IsHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#49](https://github.com/ccz181078/busycoq/pull/49) | [`M_1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LAHHH.lean`](../../Halt/M_1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LAHHH.lean) |
| `1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB` | `IsHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#75](https://github.com/ccz181078/busycoq/pull/75) | [`M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.lean`](../../Halt/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.lean) |
| `1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_---0RA` | `IsHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#105](https://github.com/ccz181078/busycoq/pull/105) | [`M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.lean`](../../Halt/M_1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_HHH0RA.lean) |
| `1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RD---` | `IsHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#49](https://github.com/ccz181078/busycoq/pull/49) | [`M_1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RDHHH.lean`](../../Halt/M_1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RDHHH.lean) |
| `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LD_1RD1RA` | `IsHalt` | Standalone | — | Omitted&nbsp;(multi-shard) |
| `1RB0LC_1LA1RB_0LD1LC_1RE1LF_0RE0RB_---0LE` | `IsHalt` | Standalone | — | Omitted&nbsp;(multi-shard) |
| `1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---` | `IsHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#108](https://github.com/ccz181078/busycoq/pull/108) | Omitted&nbsp;(multi-shard) |
| `1RB0LE_0RC---_1RD0LA_1RE0RF_1LC1RD_1RE1RA` | `IsHalt` | Standalone | — | Omitted&nbsp;(multi-shard) |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1LB---` | `IsHalt` | Standalone | — | Omitted&nbsp;(multi-shard) |
| `1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---` | `IsHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#102](https://github.com/ccz181078/busycoq/pull/102) | Omitted&nbsp;(multi-shard) |
| `1RB0RC_1RC1LB_1LD1RA_1LE0LB_---1LF_0LF0LC` | `IsHalt` | Direct&nbsp;(reduction) | — | Omitted&nbsp;(multi-shard) |
| `1RB0RE_1LC0RA_1LA1LD_0LC1LF_0LB1RB_1RA---` | `IsHalt` | Standalone | [`busycoq`&nbsp;#33](https://github.com/ccz181078/busycoq/pull/33) | Omitted&nbsp;(multi-shard) |
| `1RB1LA_0RC1RD_1LC0LA_1LE1RE_0RB0LF_---0LD` | `IsHalt` | Standalone | — | Omitted&nbsp;(multi-shard) |
| `1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC` | `IsHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#66](https://github.com/ccz181078/busycoq/pull/66) | Omitted&nbsp;(multi-shard) |
| `1RB1LE_0RC1RF_1LD1RD_1LA0LB_1RC0LD_0RC---` | `IsHalt` | Standalone | [`busycoq`&nbsp;#66](https://github.com/ccz181078/busycoq/pull/66) | Omitted&nbsp;(multi-shard) |
| `1RB1LF_1LC1RE_1LD1RD_1LA0LB_0RC---_1RC0LD` | `IsHalt` | Standalone | [`busycoq`&nbsp;#66](https://github.com/ccz181078/busycoq/pull/66) | Omitted&nbsp;(multi-shard) |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE` | `IsHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#109](https://github.com/ccz181078/busycoq/pull/109) | Omitted&nbsp;(multi-shard) |
| `1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---` | `IsHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#100](https://github.com/ccz181078/busycoq/pull/100) | Omitted&nbsp;(multi-shard) |
| `1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_---1RD` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#30](https://github.com/ccz181078/busycoq/pull/30) | [`M_1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_HHH1RD.lean`](../../NonHalt/M_1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_HHH1RD.lean) |
| `1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` | `IsNotHalt` | Standalone | — | [`M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.lean`](../../NonHalt/M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.lean) |
| `1RB0LC_1LC0RE_1LA1LD_1LA1LF_0RB1RA_1LC---` | `IsNotHalt` | Standalone | — | [`M_1RB0LC_1LC0RE_1LA1LD_1LA1LF_0RB1RA_1LCHHH.lean`](../../NonHalt/M_1RB0LC_1LC0RE_1LA1LD_1LA1LF_0RB1RA_1LCHHH.lean) |
| `1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA` | `IsNotHalt` | Direct&nbsp;(shared&nbsp;bridge) | — | [`M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA.lean`](../../NonHalt/M_1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_HHH0LA.lean) |
| `1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_---0RC` | `IsNotHalt` | Direct&nbsp;(shared&nbsp;bridge) | — | [`M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC.lean`](../../NonHalt/M_1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_HHH0RC.lean) |
| `1RB0LE_1RC---_0RD0RB_1RE0LA_1RF0LF_1LD1RF` | `IsNotHalt` | Standalone | — | [`M_1RB0LE_1RCHHH_0RD0RB_1RE0LA_1RF0LF_1LD1RF.lean`](../../NonHalt/M_1RB0LE_1RCHHH_0RD0RB_1RE0LA_1RF0LF_1LD1RF.lean) |
| `1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE` | `IsNotHalt` | Direct&nbsp;(shared&nbsp;bridge) | — | [`M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE.lean`](../../NonHalt/M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE.lean) |
| `1RB0RC_1LC1RB_0RE1LD_0LC1LA_1RF1RA_---0RB` | `IsNotHalt` | Standalone | — | [`M_1RB0RC_1LC1RB_0RE1LD_0LC1LA_1RF1RA_HHH0RB.lean`](../../NonHalt/M_1RB0RC_1LC1RB_0RE1LD_0LC1LA_1RF1RA_HHH0RB.lean) |
| `1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB` | `IsNotHalt` | Direct&nbsp;(shared&nbsp;bridge) | — | [`M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB.lean`](../../NonHalt/M_1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_HHH0LB.lean) |
| `1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LB---` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#103](https://github.com/ccz181078/busycoq/pull/103) | [`M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.lean`](../../NonHalt/M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.lean) |
| `1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_---1LC` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#31](https://github.com/ccz181078/busycoq/pull/31) | [`M_1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_HHH1LC.lean`](../../NonHalt/M_1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_HHH1LC.lean) |
| `1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB` | `IsNotHalt` | Standalone | — | [`M_1RB1RA_1RC1LB_1LD0RA_1LA0LE_HHH0LF_0RC0LB.lean`](../../NonHalt/M_1RB1RA_1RC1LB_1LD0RA_1LA0LE_HHH0LF_0RC0LB.lean) |
| `1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA` | `IsNotHalt` | Direct&nbsp;(shared&nbsp;bridge) | — | [`M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA.lean`](../../NonHalt/M_1RB1RF_1LC0RF_1LE0LD_1RC0LB_HHH1RA_1LB1RA.lean) |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#152](https://github.com/ccz181078/busycoq/pull/152) | [`M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE.lean`](../../NonHalt/M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE.lean) |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#153](https://github.com/ccz181078/busycoq/pull/153) | [`M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_1RB0RE.lean`](../../NonHalt/M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_1RB0RE.lean) |
| `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#155](https://github.com/ccz181078/busycoq/pull/155) | [`M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE.lean`](../../NonHalt/M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE.lean) |
| `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#154](https://github.com/ccz181078/busycoq/pull/154) | [`M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.lean`](../../NonHalt/M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.lean) |
| `1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA` | `IsNotHalt` | Direct&nbsp;(acceleration) | — | Omitted&nbsp;(multi-shard) |
| `1RB1RB_0LC0LD_0LE1LD_1LB0RE_1RA0RF_1RD---` | `IsNotHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#56](https://github.com/ccz181078/busycoq/pull/56) | Omitted&nbsp;(multi-shard) |
| `1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA` | `IsNotHalt` | Direct&nbsp;(reduction) | — | Omitted&nbsp;(multi-shard) |

## Cross-Directory and Retired Stack Machines

To keep every machine in a single canonical `BusyBeaver.M_<TM>` namespace, three additional groups of stacked machines live outside `StackReduction/`:

- **Active Stacked Holdouts in Sister Directories (`6` machines):** Six active stacked holdouts are formalized with stronger `HasOdometerReduction` / `IsValidAcceleration` theorems in [`OdometerReduction/`](../OdometerReduction/README.md) ([`1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD`](../OdometerReduction/M_1RB1RF_1LC1LF_HHH1LD_1LE0RA_1RE1LB_1RD0LD.lean), [`1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---`](../OdometerReduction/M_1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RBHHH.lean), [`1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`](../OdometerReduction/M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD.lean), [`1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD`](../OdometerReduction/M_1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_HHH1RD.lean), [`1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`](../OdometerReduction/M_1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_HHH1RA.lean), [`1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA`](../OdometerReduction/M_1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_HHH1RA.lean)). Together with the `144` machines in `StackReduction/` after Part 4, all `150` of these active stacked holdouts are now represented.
- **Lifted to Fixed-Arity Counter Reductions (`3` machines in [`FixedArityReduction/`](../FixedArityReduction/README.md)):** [`1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`](../FixedArityReduction/M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE.lean) (Wiki); [`1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC`](../FixedArityReduction/M_1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_HHH1LC.lean) (Rosetta Stone 4-counter hub); [`1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`](../FixedArityReduction/M_1RB1RF_1LC1LF_0RE1LD_0LB1LD_HHH1RC_1RA0RD.lean) (Wiki).
- **Prior-Baseline Equivalence Merges (`9` classes):** Nine additional baseline stack holdouts whose equivalence classes were retired prior to the current active census are likewise omitted here.

## Stacked Reduction Equations (7 Examples)

### [`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`](./M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF.lean)

Over states $C(a, L, R)$ with $a \in \mathbb{N}$ and $L, R \in \mathbb{N}^{\ast}$, define the right-to-left stack transfer $\tau$ by

$$
\tau(a, L, \varepsilon) = C(a, L, [0]), \qquad \tau(a, L, [d] \cdot R) = \tau(d, [a] \cdot L, R).
$$

Starting from $s_0 = C(0, [0], [1])$ (after 19 TM steps),

$$
T(C(a, L, R)) = \begin{cases}
  \mathrm{Halt} & \text{if } a = 0 \text{ and } L = \varepsilon, \\
  \tau(b, L', \beta_1(\beta_1(R))) & \text{if } a = 0 \text{ and } L = [b] \cdot L', \\
  C(0, \varepsilon, [0] \cdot R) & \text{if } a = 1 \text{ and } L = \varepsilon, \\
  C(b + 1, L', [0] \cdot R) & \text{if } a = 1 \text{ and } L = [b] \cdot L', \\
  C(a - 2, \beta_1(L), \beta_1(R)) & \text{if } a \ge 2.
\end{cases}
$$

**High-level acceleration ($T_{\mathrm{HL}}$):** Restricting to the Poincaré return section $R = [0]$ eliminates the right stack completely over $C_{\mathrm{HL}}(a, L) := C(a, L, [0])$. With $\tau_{\mathrm{HL}}(a, L, \varepsilon) = C_{\mathrm{HL}}(a, L)$ and $\tau_{\mathrm{HL}}(a, L, [d] \cdot R) = \tau_{\mathrm{HL}}(d, [a] \cdot L, R)$, define $\mathcal{E}(a, L, R)$ for $k = \lfloor a/2 \rfloor$ and $R_1 = \beta_1^k(R)$ by

$$
\mathcal{E}(a, L, R) = \begin{cases}
  \mathrm{Halt} & \text{if } L = \varepsilon \text{ and } a \le 1, \\
  \tau_{\mathrm{HL}}(k - 1, \varepsilon, \beta_1^2(R_1)) & \text{if } L = \varepsilon \text{ and } a \ge 2 \text{ is even}, \\
  \mathcal{E}(k, \varepsilon, [0] \cdot R_1) & \text{if } L = \varepsilon \text{ and } a \ge 3 \text{ is odd}, \\
  \tau_{\mathrm{HL}}(b + k, L', \beta_1^2(R_1)) & \text{if } L = [b] \cdot L' \text{ and } a \text{ is even}, \\
  \mathcal{E}(b + k + 1, L', [0] \cdot R_1) & \text{if } L = [b] \cdot L' \text{ and } a \text{ is odd}.
\end{cases}
$$

Starting from $s_{0,\mathrm{HL}} = C_{\mathrm{HL}}(3, [0])$ (1 `next` step from $s_0$), $T_{\mathrm{HL}}(C_{\mathrm{HL}}(a, L)) = \mathcal{E}(a, L, [0])$.

### [`1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`](./M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB.lean)

Over states $C(a, L, R)$ with $a \in \mathbb{N}$ and $L, R \in \mathbb{N}^{\ast}$, define $\delta : \mathbb{N}^{\ast} \to \mathbb{N}^{\ast}$ by

$$
\delta(\varepsilon) = [0], \qquad \delta([d]) = [d + 1], \qquad \delta([d, r] \cdot S) = [r + d + 2] \cdot S,
$$

and write $(b, L') = (1, \varepsilon)$ if $L = \varepsilon$ and $(b, L') = (c + 2, L_1)$ if $L = [c] \cdot L_1$. Starting from $s_0 = C(1, \varepsilon, [0, 0])$ (after 12 TM steps), $T(C(a, L, R)) = \sigma(a, L, R)$, where

$$
\sigma(a, L, R) = \begin{cases}
  \mathrm{Halt} & \text{if } R = \varepsilon, \\
  C(b, L', [a + 2, 0]) & \text{if } R = [0], \\
  C(b, L', [a + r + 3] \cdot \delta(R')) & \text{if } R = [0, r] \cdot R', \\
  \sigma(0, [a] \cdot L, R') & \text{if } R = [1] \cdot R', \\
  C(a + 2, L, [r - 2] \cdot \delta(R')) & \text{if } R = [r] \cdot R' \text{ with } r \ge 2.
\end{cases}
$$

**High-level acceleration ($T_{\mathrm{HL}}$):** Contracting all $k = \lfloor r_0 / 2 \rfloor$ parity-peel steps of $r_0$ together with arbitrary leading $1$-scans defines $\sigma_{\mathrm{HL}}$ on $C_{\mathrm{HL}}(a, L, R) := C(a, L, R)$ from $s_{0,\mathrm{HL}} = C_{\mathrm{HL}}(1, \varepsilon, [0, 0])$ by $T_{\mathrm{HL}}(C_{\mathrm{HL}}(a, L, R)) = \sigma_{\mathrm{HL}}(a, L, R)$, where $\sigma_{\mathrm{HL}}(a, L, \varepsilon) = \mathrm{Halt}$ and, for $R = [r_0] \cdot R'$ with $k = \lfloor r_0 / 2 \rfloor$, $R_k = \delta^k(R')$, and $a_1 = a + 2k$:

$$
\sigma_{\mathrm{HL}}(a, L, [r_0] \cdot R') = \begin{cases}
  C_{\mathrm{HL}}(b, L', [a_1 + 2, 0]) & \text{if } r_0 \text{ is even and } R_k = \varepsilon, \\
  C_{\mathrm{HL}}(b, L', [a_1 + r + 3] \cdot \delta(R'')) & \text{if } r_0 \text{ is even and } R_k = [r] \cdot R'', \\
  \sigma_{\mathrm{HL}}(0, [a_1] \cdot L, R_k) & \text{if } r_0 \text{ is odd}.
\end{cases}
$$

### [`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`](./M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA.lean)

Over states $C(a, b, L, r, R)$ and $F(a, b, L, r, R)$ with $a, b, r \in \mathbb{N}$ and $L, R \in \mathbb{N}^{\ast}$, write $(c^+, L') = (0, \varepsilon)$ if $L = \varepsilon$ and $(c^+, L') = (c + 1, L_1)$ if $L = [c] \cdot L_1$. Starting from $s_0 = F(1, 0, \varepsilon, 0, \varepsilon)$ (after 16 TM steps),

$$
\begin{aligned}
  T(C(a, b, L, r, R)) &= \begin{cases}
    \mathrm{Halt} & \text{if } a = 0 \text{ and } b = 0, \\
    F(b + 2, c^+, L', r, R) & \text{if } a = 0,\ b \ge 1 \text{ is odd}, \\
    C(b - 2, c^+, L', 0, [r + 1] \cdot R) & \text{if } a = 0,\ b \ge 2 \text{ is even}, \\
    F(a - 1, b, L, 0, [r] \cdot R) & \text{if } a \ge 1,
  \end{cases} \\
  T(F(a, b, L, r, R)) &= \begin{cases}
    C(a' + 2, b, L, 0, \varepsilon) & \text{if } r \text{ is even and } R = \varepsilon, \\
    F(0, b + 1, L, a', \varepsilon) & \text{if } r \text{ is even and } R = [0], \\
    F(a' + 3, b + 1, L, e, R') & \text{if } r \text{ is even},\ R = [0, e] \cdot R',\ a' \text{ even}, \\
    C(a' - 1, b + 1, L, 0, [e + 1] \cdot R') & \text{if } r \text{ is even},\ R = [0, e] \cdot R',\ a' \text{ odd}, \\
    F(0, b + 1, L, a', [d] \cdot R') & \text{if } r \text{ is even and } R = [d + 1] \cdot R', \\
    C(a', b, L, 0, [0]) & \text{if } r \text{ is odd and } R = \varepsilon, \\
    F(0, a' + 1, [b] \cdot L, e, R') & \text{if } r \text{ is odd and } R = [e] \cdot R',
  \end{cases}
\end{aligned}
$$

where $a' = a + 2\lfloor r/2 \rfloor$.

**High-level acceleration ($T_{\mathrm{HL}}$):** Eliminating $C$ yields a single-constructor system on $F_{\mathrm{HL}}(a, b, L, r, R) := F(a, b, L, r, R)$ starting from $s_{0,\mathrm{HL}} = F_{\mathrm{HL}}(1, 0, \varepsilon, 0, \varepsilon)$, where every $C(u, v, L, r, R)$ transition in $T(F(\dots))$ is contracted via

$$
\Xi(u, v, L, r, R) = \begin{cases}
  F_{\mathrm{HL}}(u - 1, v, L, 0, [r] \cdot R) & \text{if } u \ge 1, \\
  \mathrm{Halt} & \text{if } u = 0 \text{ and } (v = 0 \text{ or } (v = 2 \text{ and } L = \varepsilon)), \\
  F_{\mathrm{HL}}(v + 2, c^+, L', r, R) & \text{if } u = 0 \text{ and } v \ge 1 \text{ is odd}, \\
  \Xi(0, c + 1, L_1, 0, [r + 1] \cdot R) & \text{if } u = 0,\ v = 2,\ L = [c] \cdot L_1, \\
  F_{\mathrm{HL}}(v - 3, c^+, L', 0, [0, r + 1] \cdot R) & \text{if } u = 0 \text{ and } v \ge 4 \text{ is even}.
\end{cases}
$$

### [`1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`](./M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA.lean)

Over states $D(a, b, L, R)$ and $E(a, L, R)$ with $a, b \in \mathbb{N}$ and $L, R \in \mathbb{N}^{\ast}$, define

$$
\sigma_D(a, b, L, \varepsilon) = D(a, b, L, \varepsilon), \qquad \sigma_D(a, b, L, [d] \cdot R) = \sigma_D(d, a, [b] \cdot L, R).
$$

Starting from $s_0 = D(1, 0, \varepsilon, \varepsilon)$ (after 7 TM steps), with $k = \lfloor a/2 \rfloor$:

$$
\begin{aligned}
  T(D(a, b, L, R)) &= \begin{cases}
    E(b + k, L, [k]) & \text{if } a \text{ is even and } R = \varepsilon, \\
    E(b + k, L, [d + k + 1] \cdot R') & \text{if } a \text{ is even and } R = [d] \cdot R', \\
    D(k, b + k + 2, \beta_1(L), \varepsilon) & \text{if } a \text{ is odd and } R = \varepsilon, \\
    \sigma_D(d + k + 1, b + k + 2, \beta_1(L), R') & \text{if } a \text{ is odd and } R = [d] \cdot R',
  \end{cases} \\
  T(E(a, L, R)) &= \begin{cases}
    \mathrm{Halt} & \text{if } a = 0 \text{ and } L = \varepsilon, \\
    E(b, L', [0] \cdot R) & \text{if } a = 0 \text{ and } L = [b] \cdot L', \\
    \sigma_D(0, 1, [0], R) & \text{if } a = 1 \text{ and } L = \varepsilon, \\
    \sigma_D(0, b + 2, \beta_1(L'), R) & \text{if } a = 1 \text{ and } L = [b] \cdot L', \\
    D(a - 2, 0, \varepsilon, [0] \cdot R) & \text{if } a \ge 2 \text{ and } L = \varepsilon, \\
    D(a - 2, b + 1, L', [0] \cdot R) & \text{if } a \ge 2 \text{ and } L = [b] \cdot L'.
  \end{cases}
\end{aligned}
$$

**High-level acceleration ($T_{\mathrm{HL}}$):** Restricting to $R = \varepsilon$ eliminates both $E$ and the right stack $R$ on $D_{\mathrm{HL}}(a, b, L) := D(a, b, L, \varepsilon)$. With $\sigma_{D,\mathrm{HL}}(a, b, L, \varepsilon) = D_{\mathrm{HL}}(a, b, L)$ and $\sigma_{D,\mathrm{HL}}(a, b, L, [d] \cdot R) = \sigma_{D,\mathrm{HL}}(d, a, [b] \cdot L, R)$, define $\mathcal{R}_E(a, L, r_0, R')$ (writing $k_2 = \lfloor (a - 2)/2 \rfloor$ when $a \ge 2$) by

$$
\begin{aligned}
  \mathcal{R}_E(a, \varepsilon, r_0, R') &= \begin{cases}
    \mathrm{Halt} & \text{if } a = 0, \\
    \sigma_{D,\mathrm{HL}}(0, 1, [0], [r_0] \cdot R') & \text{if } a = 1, \\
    \sigma_{D,\mathrm{HL}}(k_2 + 1, k_2 + 2, [0], [r_0] \cdot R') & \text{if } a \ge 3 \text{ is odd}, \\
    \mathcal{R}_E(k_2, \varepsilon, k_2 + 1, [r_0] \cdot R') & \text{if } a \ge 2 \text{ is even},
  \end{cases} \\
  \mathcal{R}_E(a, [b] \cdot L', r_0, R') &= \begin{cases}
    \mathcal{R}_E(b, L', 0, [r_0] \cdot R') & \text{if } a = 0, \\
    \sigma_{D,\mathrm{HL}}(0, b + 2, \beta_1(L'), [r_0] \cdot R') & \text{if } a = 1, \\
    \sigma_{D,\mathrm{HL}}(k_2 + 1, b + k_2 + 3, \beta_1(L'), [r_0] \cdot R') & \text{if } a \ge 3 \text{ is odd}, \\
    \mathcal{R}_E(b + k_2 + 1, L', k_2 + 1, [r_0] \cdot R') & \text{if } a \ge 2 \text{ is even}.
  \end{cases}
\end{aligned}
$$

Starting from $s_{0,\mathrm{HL}} = D_{\mathrm{HL}}(1, 0, \varepsilon)$, with $k = \lfloor a/2 \rfloor$, $T_{\mathrm{HL}}(D_{\mathrm{HL}}(a, b, L)) = D_{\mathrm{HL}}(k, b + k + 2, \beta_1(L))$ if $a$ is odd and $\mathcal{R}_E(b + k, L, k, \varepsilon)$ if $a$ is even.

### [`1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB`](./M_1RB1LA_1LC0RE_HHH0LD_1RE0LF_1RA1RE_1LA0LB.lean)

Over states $B(P, u, R)$ with $P, R \in \mathbb{N}^{\ast}$ and $u \in \mathbb{N}$ (where $P$ holds strictly positive upper stack entries shifted by $1$ above a bottom register $u$), define the stack-increment and transfer helpers:

$$
\begin{aligned}
  \pi_k(\varepsilon, u) &= (\varepsilon, u + k), & \pi_k([p] \cdot P, u) &= ([p + k] \cdot P, u), \\
  \gamma(\varepsilon, u) &= ([u + 1], 0), & \gamma([p] \cdot P, u) &= ([p + 2] \cdot P', u') \quad \text{where } (P', u') = \pi_1(P, u), \\
  \Delta(a, P, u, \varepsilon) &= B([a + 2] \cdot P, u, \varepsilon), & \Delta(a, P, u, [r] \cdot R) &= \Delta(r, [a] \cdot P', u', R) \quad \text{where } (P', u') = \pi_1(P, u).
\end{aligned}
$$

Starting from $s_0 = B(\varepsilon, 0, \varepsilon)$ (after 1 TM step), $T(B(P, u, \varepsilon)) = \Pi(P, u, 0, \varepsilon)$ and $T(B(P, u, [r] \cdot R)) = \Pi(P, u, r + 1, R)$, where

$$
\begin{aligned}
  \Pi(\varepsilon, u, d, R) &= \begin{cases}
    \Delta(d, \varepsilon, 0, R) & \text{if } u = 0, \\
    B([0, 0], 0, R) & \text{if } u = 1,\ d = 0, \\
    B([1, 0], 0, R) & \text{if } u = 1,\ d = 1, \\
    \Delta(d - 2, [0], 0, R) & \text{if } u = 1,\ d \ge 2, \\
    \mathrm{Halt} & \text{if } u = 2, \\
    \Delta(d - 1, [u - 3], 0, R) & \text{if } u \ge 3,\ d \ge 1, \\
    B([1, 1], m, \beta_1^m(R)) & \text{if } u = 2m + 4,\ d = 0, \\
    B([1, 0], m, \varepsilon) & \text{if } u = 2m + 3,\ d = 0,\ \beta_1^m(R) = \varepsilon, \\
    \Delta(r_2, [m + 3], 1, T_2) & \text{if } u = 2m + 3,\ d = 0,\ \beta_1^m(R) = [r_2] \cdot T_2,
  \end{cases} \\
  \Pi([p] \cdot P, u, d, R) &= \begin{cases}
    B([0] \cdot P_1, u_1, R) & \text{if } p = 0,\ d = 0,\ (P_1, u_1) = \gamma(P, u), \\
    B([1] \cdot P_1, u_1, R) & \text{if } p = 0,\ d = 1,\ (P_1, u_1) = \gamma(P, u), \\
    \Delta(d - 2, P_1, u_1, R) & \text{if } p = 0,\ d \ge 2,\ (P_1, u_1) = \gamma(P, u), \\
    \Pi(P, u, 0, [d] \cdot R) & \text{if } p = 1, \\
    \Delta(d - 1, [b] \cdot P_1, u_1, R) & \text{if } p = b + 2,\ d \ge 1,\ (P_1, u_1) = \pi_1(P, u), \\
    B([1, 1] \cdot P_3, u_3, R_2) & \text{if } p = 2m + 3,\ d = 0, \\
    B([1, 0] \cdot P_3, u_3, \varepsilon) & \text{if } p = 2m + 2,\ d = 0,\ R_2 = \varepsilon, \\
    \Delta(r_2, [u_2 + 4], 1, T_2) & \text{if } p = 2m + 2,\ d = 0,\ R_2 = [r_2] \cdot T_2,\ P_2 = \varepsilon, \\
    \Delta(r_2, [q + 5] \cdot P_4, u_4, T_2) & \text{if } p = 2m + 2,\ d = 0,\ R_2 = [r_2] \cdot T_2,\ P_2 = [q] \cdot Q,
  \end{cases}
\end{aligned}
$$

with $R_2 = \beta_1^m(R)$, $(P_2, u_2) = \pi_m(P, u)$, $(P_3, u_3) = \pi_1(P_2, u_2)$, and $(P_4, u_4) = \pi_2(Q, u_2)$.

### [`1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`](./M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB.lean)

Over states $C(a, L, R)$ with $a \in \mathbb{N}$ and $L, R \in \mathbb{N}^{\ast}$, define

$$
\tau_B(\varepsilon, \varepsilon) = C(0, \varepsilon, \varepsilon), \qquad \tau_B([a] \cdot L, \varepsilon) = C(a + 1, L, \varepsilon), \qquad \tau_B(L, [d] \cdot R) = \tau_B([d] \cdot \beta_1(L), R).
$$

Write $(r, R') = (0, \varepsilon)$ when $R = \varepsilon$ and $(r, R') = (d, R_1)$ when $R = [d] \cdot R_1$. Starting from $s_0 = C(3, [0], \varepsilon)$ (after 19 TM steps),

$$
T(C(a, L, R)) = \begin{cases}
  \mathrm{Halt} & \text{if } a = 0 \text{ and } L = \varepsilon, \\
  \tau_B([r + 2, 0] \cdot L', R') & \text{if } a = 0 \text{ and } L = [0] \cdot L', \\
  \tau_B([b] \cdot L', [r + 2] \cdot R') & \text{if } a = 0 \text{ and } L = [b + 1] \cdot L', \\
  \tau_B(\beta_1^k(L), [r + k + 2] \cdot R') & \text{if } a = 2k + 1, \\
  C(k, \varepsilon, [0, r + k] \cdot R') & \text{if } a = 2k + 2 \text{ and } L = \varepsilon, \\
  C(b + k + 1, L', [0, r + k] \cdot R') & \text{if } a = 2k + 2 \text{ and } L = [b] \cdot L'.
\end{cases}
$$

**High-level acceleration ($T_{\mathrm{HL}}$):** Restricting to $R = \varepsilon$ eliminates the right stack $R$ on $C_{\mathrm{HL}}(a, L) := C(a, L, \varepsilon)$. With $\tau_{B,\mathrm{HL}}(\varepsilon, \varepsilon) = C_{\mathrm{HL}}(0, \varepsilon)$, $\tau_{B,\mathrm{HL}}([a] \cdot L, \varepsilon) = C_{\mathrm{HL}}(a + 1, L)$, and $\tau_{B,\mathrm{HL}}(L, [d] \cdot R) = \tau_{B,\mathrm{HL}}([d] \cdot \beta_1(L), R)$, define $\mathcal{U}(a, L, R)$ (writing $(r, R') = (0, \varepsilon)$ when $R = \varepsilon$ and $(d, R_1)$ when $R = [d] \cdot R_1$) by replacing $\tau_B$ with $\tau_{B,\mathrm{HL}}$ and the two $C(\dots)$ branches on $a = 2k + 2$ with recursive calls $\mathcal{U}(k, \varepsilon, [0, r + k] \cdot R')$ and $\mathcal{U}(b + k + 1, L', [0, r + k] \cdot R')$. Starting from $s_{0,\mathrm{HL}} = C_{\mathrm{HL}}(3, [0])$, $T_{\mathrm{HL}}(C_{\mathrm{HL}}(a, L)) = \mathcal{U}(a, L, \varepsilon)$.

### [`1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA`](./M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA.lean)

Over states $C_R(a, b, L, d, R)$ with $a, b, d \in \mathbb{N}$ and $L, R \in \mathbb{N}^{\ast}$, define $\hat{\beta}_1(\varepsilon) = (0, \varepsilon)$, $\hat{\beta}_1([r] \cdot S) = (r + 1, S)$, $\hat{\beta}_2(\varepsilon) = (1, \varepsilon)$, and $\hat{\beta}_2([c] \cdot S) = (c + 2, S)$. Let

$$
\begin{aligned}
  \sigma_0(b, d, L, R) &= \begin{cases}
    C_R(d + 1, c, L', r, R') & \text{if } b = 0, \\
    C_R(0, c, L', d + 1, R) & \text{if } b = 1, \\
    C_R(b - 2, c, L', 0, [d] \cdot R) & \text{if } b \ge 2,
  \end{cases} \quad (c, L') = \hat{\beta}_2(L),\ (r, R') = \hat{\beta}_1(R), \\
  \sigma_1(b, L, R) &= \begin{cases}
    C_R(0, b + 5, L, 0, \varepsilon) & \text{if } R = \varepsilon \text{ or } R = [0], \\
    C_R(r_2 + 1, b + 5, L, r, R') & \text{if } R = [0, r_2] \cdot R_3,\ (r, R') = \hat{\beta}_1(R_3), \\
    C_R(e, b + 5, L, r, R') & \text{if } R = [e + 1] \cdot R_2,\ (r, R') = \hat{\beta}_1(R_2).
  \end{cases}
\end{aligned}
$$

Starting from $s_0 = C_R(0, 0, \varepsilon, 0, \varepsilon)$ (after 5 TM steps), with $q = \lfloor a/3 \rfloor$, $b_1 = b + 2q$, and $R_1 = \beta_1^q(R)$:

$$
T(C_R(a, b, L, d, R)) = \begin{cases}
  \sigma_0(b_1, 0, L, R_1) & \text{if } d = 0 \text{ and } a \equiv 0 \pmod{3}, \\
  \sigma_1(b_1, L, R_1) & \text{if } d = 0 \text{ and } a \equiv 1 \pmod{3}, \\
  C_R(0, b_1 + 2, L, r + 1, R') & \text{if } d = 0,\ a \equiv 2 \pmod{3},\ (r, R') = \hat{\beta}_1(R_1), \\
  \sigma_0(b, d, L, R) & \text{if } d \ge 1 \text{ and } a = 0, \\
  \mathrm{Halt} & \text{if } d \ge 1 \text{ and } a = 1, \\
  C_R(d, a - 1, [b] \cdot L, r, R') & \text{if } d \ge 1,\ a \ge 2,\ (r, R') = \hat{\beta}_1(R).
\end{cases}
$$

### [`1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`](./M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.lean) (and E1 siblings [`1RB1LB_0RC0LD_...`](./M_1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RDHHH.lean), [`1RB1LC_1LA0RD_...`](./M_1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LBHHH.lean))

Over four totally-closed checkpoint modes $\lbrace \mathrm{LD}, \mathrm{D0}, \mathrm{A}, \mathrm{F} \rbrace \times \mathbb{N}^{\ast} \times (\mathbb{N} \times \mathbb{N})^{\ast}$, the left stack $L$ encodes `0`-separated blocks of `1`s ($\mathrm{enc}_L([a] \cdot L) = 1^a 0\,\mathrm{enc}_L(L)$ head-outward) and the right stack $R$ encodes `(001)`-runs separated by `0 1^s` tags ($\mathrm{enc}_R([(k, s)] \cdot R) = (001)^k 0 1^s\,\mathrm{enc}_R(R)$ head-outward). All three machines in this E1 isomorphism class share the identical accelerated transition map `next`, starting from:

- `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`: $A(\varepsilon, \varepsilon)$ (0 raw steps),
- `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` (state relabelling `![4, 3, 2, 0, 1, 5]`): $D_0(\varepsilon, \varepsilon)$ (0 raw steps),
- `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` (mirrored state relabelling `![2, 1, 0, 3, 4, 5]`): $A([2], \varepsilon)$ (3 raw steps).

In addition to one-step halting witnesses such as `D0 [] [(0, 3)]`, three infinite parametric families of right-end checkpoints halt for every $q \in \mathbb{N}$: $F([3q + 1, 9q + 1], \varepsilon)$, $F([3q + 1, 9q + 5], \varepsilon)$, and $F([3q + 1, 9q + 6], \varepsilon)$.

---
