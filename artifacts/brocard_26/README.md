# 26-State Brocard Machine (`brocard_26`)

* **Instance:** `brocard` (`brocard_27 -> brocard_26`, `-1` state / `-3.70%`)
* **Reference Machine:** `27` states, `2` symbols, `53` non-halting transitions ([`artifacts/brocard_27/machine.txt`](../brocard_27/machine.txt), SHA-256: `97fe0a3e279374757975bada0c3e8d057cf4e47ecba28d0afa3013b3e7c439a6`)
* **Candidate Machine:** `26` states, `2` symbols, `51` non-halting transitions ([`machine.txt`](machine.txt), SHA-256: `c8dcbf0f5cb26036357b671d970df1712e0972fa0dd47f616fee6253512a03ec`; unique halting cell `(21, 0) = ---` = `M0/0`; all `51/51` non-halting transitions visited by step `1,460`)
* **Runtime Steps (`n = 4..8`):** `70` vs. `45` bootstrap steps to enter `n = 4`; `360,974` vs. `360,343` steps to enter `n = 7` (`+0.18%`); `23,454,550` vs. `23,024,067` steps to enter `n = 8` (`+1.87%`)
* **Formal Equivalence Proof:** [`Cryptids/Brocard26.lean`](../../Cryptids/Brocard26.lean) (`candidate_fewer_states`: `0` axioms `[]`; `candidate_equivalent`: constructive `["propext", "Quot.sound"]`, zero `Classical.choice`)
* **End-to-End Semantics Proof:** [`Cryptids/Semantics/Brocard26.lean`](../../Cryptids/Semantics/Brocard26.lean) (`halts_candidate_iff_exists_square`: constructive `["propext", "Quot.sound"]`; `halts_candidate_iff_not_brocard`: `Halts candidate ↔ ¬ BrocardConjecture`)
* **Attribution:** Contributed by Raidh Shaaz Waleed (with AI assistance in Antigravity), compressing Daniel Veljjanoski's 27-state machine [`brocard_27`](../brocard_27/README.md).

## `bbchallenge`-Style Standard Format (`A`–`Z`)

Note: With `26` states (`0`–`25`), `Z` denotes ordinary state `25` (`Bs`), not halt; the unique halting transition is `---` at `(21, 0)` (`M0` reading `0`).

```text
1LC0RL_0LC1LB_1RD1LC_0RW0RE_0RJ1RE_0RG1RF_1LH1RG_0LI1LH_1RJ1LI_0LB0RF_0RA1LK_0RM1RL_1LN1RM_0LO0LP_0LV1RL_0LQ1LP_1RR1LQ_0RS0RL_0RT0RS_0LU0RT_0LU0LB_---1LW_1LD1LX_0RZ1LY_0RZ1LV_1LK1RZ
```

## Mathematical Overview of the `27 -> 26` State Reduction

`brocard_26` preserves the unary factorial-over-8 / triangularity architecture of `brocard_27` (`n! + 1 = m^2` with `n ≥ 4` iff `n! / 8` is triangular, with the mod-4 warm-up gate suppressing `n = 4, 5, 7` since `32 ∣ n!` iff `n ≥ 8`) while eliminating merge state `X` (state `10` of `brocard_27`):

1. **Elimination of `X` (`EN(0) → M1(1) → M2(0) → Bs`):**
   At the end of multiplication, `EN` reading `0` enters `M1` (`0R22`) instead of a dedicated merge state `X`. On the first `1` of template `B`, `M1(1) → 1L23` (`M2`) steps left onto the separator `0`, `M2(0) → 0R25` (`Bs`) steps right into `Bs`, and `Bs` walks right across `B` and fills the separator between `B` and the copied block (`Bs(0) = 1L10` = `TLs`), handing directly to `TLs` to rewind to `TLx` (`testCfg (n + 1) (V (n + 1) + 1)`).
2. **Self-Terminating Suppressed-Success Re-Test (`Bs(0) = 1L10`):**
   Because `Bs(0)` now jumps to `TLs` (`10`) instead of `ER` (`17`), a triangular success suppressed by the mod-4 gate (`M ≡ 2` or `3 (mod 4)`, which occurs at `n = 4, 5, 7`) refills `B`'s hole and returns via `TLs → TLx → TR0` to re-run the triangular chunk loop starting at the strictly larger chunk size `S` (`advCfg n 0 (a + 1) S 0`). Every re-success strictly increases `S`, so constructive induction on `a + 2 - S` (`retest_loop` and `chunk_loop_from` in `Cryptids/Brocard26.lean`) proves that the re-test always fails once `S > M` and erases `S` via `ER`/`ER2`/`ER3` into `roundCfg n (M - 1)`. For all `n ≥ 8`, `n! / 8 ≡ 0 (mod 4)`, so no re-test ever occurs at live rounds.
3. **70-Step Zero-Extra-State Blank-Tape Bootstrap (`51/51` Active Cells Visited):**
   Started in state `0` (`TLx`) on the all-zero tape, `brocard_26` uses `TLx(0) = 1L2` (`LN1`) and the loop-unused cell `M1(0) = 1L3` (`EN`) to pass through `testCfg 2 2` at step `16` (where `B = 1 ≡ 1 (mod 4)` hits `M1(0) = 1L3` to jump back into `EN` and grow `N` from `2` to `4`) and land cleanly at `testCfg 4 4` (`N = 4`, `B = 4! / 8 + 1 = 4`) at step `70` (`start` in `Cryptids/Brocard26.lean`). Every one of the `51` non-halting transitions is executed by step `1,460`.

## Runtime Comparison (`n = 4..8`)

| Round Entry (`testCfg n (n!/8 + 1)`) | `n! / 8` | `brocard_27` Steps | `brocard_26` Steps | Overhead |
| :--- | ---: | ---: | ---: | ---: |
| `n = 4` (boot complete) | `3` | `45` | `70` | `+25` |
| `n = 5` | `15` | `391` | `532` | `+36.06%` |
| `n = 6` | `90` | `8,001` | `8,632` | `+7.89%` |
| `n = 7` | `630` | `360,343` | `360,974` | `+0.18%` |
| `n = 8` (first live round) | `5,040` | `23,024,067` | `23,454,550` | `+1.87%` |
