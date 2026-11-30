# 19-State Goldbach Machine (`goldbach_19`)

* **Instance:** `goldbach` (`goldbach_21 -> goldbach_19`, overall `25 -> 21 -> 19`)
* **Reference Machine:** `21` states, `2` symbols, `41` non-halting transitions ([`artifacts/goldbach_21/machine.txt`](../goldbach_21/machine.txt), SHA-256: `b248827bd190d5aedcc9ed6eae5e85f58ed43df8208b0406a9f477fdb2607602`)
* **Candidate Machine:** `19` states, `2` symbols, `37` non-halting transitions ([`machine.txt`](machine.txt), SHA-256: `8380a046788e3187b6bef897c0bcadee934c8391b40203e3ceae456c6a970f44`; unique halting cell `(2, 0) = ---`)
* **Runtime Steps (`n = 4..40`):** `180,247` candidate steps vs. `339,411` (`goldbach_21`, `1.88x` speedup) and `170,966` (`goldbach_25`) through completion of `n = 40` (`50` vs. `125` bootstrap steps to enter `n = 4`; `605,527,702` vs. `823,300,953` steps through completion of `n = 300`, `1.36x` speedup over `goldbach_21`)
* **Formal Equivalence Proof:** [`Cryptids/Goldbach19.lean`](../../Cryptids/Goldbach19.lean) (`candidate_fewer_states`: `0` axioms `[]`; `candidate_equivalent`: constructive `["propext", "Quot.sound"]`, zero `Classical.choice`)
* **End-to-End Semantics Proof:** [`Cryptids/Semantics/Goldbach19.lean`](../../Cryptids/Semantics/Goldbach19.lean) (`Halts candidate ↔ ¬ GoldbachConjecture`)
* **Attribution:** Contributed by `Teruhashisama` with assistance from **Gemini-neon**.

## `bbchallenge` Standard Format (`A`–`S`)

```text
1LK1LA_0RM0LB_---1RD_0RO0LE_1LS1LN_1RM0LF_1RG0RH_1RI1RH_0LA0LL_1LQ1RC_1RP1RJ_1LF1LL_0RG1LB_0LB0LN_0RE0RJ_0RR1RP_0RD0LK_0LJ1LE_1LI0LQ
```

## Mathematical Overview of the `21 -> 19` State Reduction

`goldbach_19` (`goldbach_19_k14_boot`) eliminates **2 further states** relative to `goldbach_21` (`-9.52%`; **6 states / `-24.00%`** relative to `goldbach_25`) while nearly halving runtime through `n = 40`:

1. **50-Step Zero-Cost Blank-Tape Bootstrap:** Starting from state `0` on the all-zero tape, the machine reuses kernel and outer transitions to build `1110111` (`stageCfg 0 = pairCfg 2 2`, representing `n = 4`) in exactly `50` steps (`boot_50` in `Cryptids/Goldbach19.lean`).
2. **14-State Single-Zero-Safe Primality Kernel (`states 0..13`):** Given any unary block `1^(p+1)` flanked by just a single separating `0` on each side (`L 0 [14:1] 1^p 0 R`), the kernel runs trial division `d = 2, ..., p - 1` using a split divisor counter `1^a 0 1^b` (`a + b = d`) and an 8-state modulo-subtraction inner loop (`states 0, 1, 5, 6, 7, 8, 11, 12`) without touching cells outside the guard zeros:
   - `p = 1`: halts in `2` steps at `(2, 0) = ---`.
   - `IsPrime p`: exits at `L 0 0 1^p 0 [14:] R`, landing directly on the entry cell of the right block `q` (or the blank zero after `q`).
   - Composite `p`: restores all `p + 1` ones and exits at `L 0 1^(p+1) [15:0] R`.
3. **5-State Unified Outer Controller (`states 14..18`):** Merges left-block composite recovery, right-block composite recovery, and double-prime block merging around a single **3-step lossless net-left-shift loop** (`16(1) -> 0L10 -> 10(1) -> 1R9 -> 9(0) -> 1L16`), a **6-step separator hop** (`zero_hop_16`), and an **8-step automatic left-boundary bounce** (`left_bounce_16`).

## Runtime Comparison (`n = 4..300`)

| Machine | States / Non-Halting Cells | Boot (`n = 4`) | Finish `n = 40` (`-> 42`) | Finish `n = 100` (`-> 102`) | Finish `n = 200` (`-> 202`) | Finish `n = 300` (`-> 302`) | Speedup vs. `goldbach_21` (`-> 302`) |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `goldbach_25` | `25 / 49` | `49` | `170,966` | `6,714,104` | `110,942,882` | `554,548,898` | `1.485x` |
| `goldbach_21` | `21 / 41` | `125` | `339,411` | `11,580,401` | `173,537,165` | `823,300,953` | `1.000x` |
| **`goldbach_19`** | **`19 / 37`** | **`50`** | **`180,247`** | **`7,681,657`** | **`125,165,716`** | **`605,527,702`** | **`1.360x`** |
