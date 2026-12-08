# Related Work & Literature Lineage (`RELATED_WORK.md`)

To evaluate the independence of mathematical statements from formal axiomatic systems via the Busy Beaver function $\text{BB}(Q, 2)$, Yedidia and Aaronson (2016) initiated the systematic construction of small, standard 2-symbol deterministic Turing machines whose halting is equivalent to the falsity of major conjectures or the inconsistency of foundational axiom systems.

---

## Cost-Model Convention: Standard `(Q, 2)` Turing Machines

All baselines and candidate reductions in this repository adhere to the standard **Radó / bbchallenge `(Q, 2)` cost model**:
1. **Tape:** Two-way infinite binary tape ($\Gamma = \{0, 1\}$), initialized entirely to the blank symbol $0$.
2. **Initial State:** Deterministic start state $q_0 = 0$.
3. **Transition Function:** Partial function $\delta : \text{Fin}(Q) \times \text{Fin}(2) \to \text{Option}(\text{Fin}(2) \times \{\text{L}, \text{R}\} \times \text{Fin}(Q))$, where `none` (`---`) denotes an immediate halting transition.
4. **Formal Equivalence Requirement:** The candidate machine must satisfy `Halts candidate <-> Halts reference` from the blank tape, proved in Lean 4 using only standard axioms (all twelve state reductions—`Goldbach21`, `Goldbach19`, `Zf380`, `Zf173`, `Riemann104`, `Riemann95`, `ErdosTernary14`, `WeakCollatz41`, `WeakCollatz27`, `WeakCollatz17`, `WeakCollatz16`, and `WeakCollatz15`—prove this constructively using only `["propext", "Quot.sound"]` with no `Classical.choice`). Likewise, for `ZF` consistency (`zf_173`, `zf_380`, `zf_393`, `zf_432`), all machine-to-proof-search equivalences (`Halts M <-> ZFInconsistent`) are proved constructively in Lean without `Classical.choice`, blocking classical `Con(ZF)` shortcuts via `Cryptids/Semantics/Zf/Soundness.lean` or `Classical.em` + [`digama0/ConZF`](https://github.com/digama0/ConZF) (see [`Cryptids/Semantics/README.md`](Cryptids/Semantics/README.md#foundational-note-conzf-in-lean-and-constructive-equivalence) for the distinction between this constructive Lean correspondence, internalizing the reduction inside `PA`/`ZF`, and full `ZF`-independence).

---

## Historical Progression by Domain

Community records for conjecture-checking and ZFC-independent Turing machines are tracked on the Busy Beaver Challenge wiki ([Larger Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids#Larger_Cryptids) and [Logical Independence](https://wiki.bbchallenge.org/wiki/Logical_independence)).

- **Goldbach (`goldbach_21`, `goldbach_19`):** Reduces `goldbach_25` (`25 -> 21 -> 19` states, `-24.00%` overall).
- **ZF Consistency (`zf_173`, `zf_380`, `zf_393`, `zf_432`) and Riemann Hypothesis (`riemann_95`, `riemann_104`, `riemann_120`, `riemann_744`):** Compiler and algorithmic reworks by Andrew Wade (`zf_393`, `393` states for ZF, Aug 2026) and Joseph M. Shunia (`riemann_120`, `120` states for RH, Sept 2026) improved over `zf_432` (`432` states, 2025) and `riemann_744` (`744` states, 2016); `zf_380` (`393 -> 380` states) and `riemann_104` / `riemann_95` (`120 -> 104 -> 95` states) further reduced both baselines, and `zf_173` reduces James Chang's 192-state `ZF192` (`192 -> 173` states, `380 -> 173` vs. `zf_380`) with constructive Lean 4 semantics and full `PAProvable` internalization. This repository provides Lean 4 end-to-end semantics proofs across all of `goldbach_21`, `goldbach_25`, `zf_173`, `zf_380`, `zf_393`, `zf_432`, `riemann_95`, `riemann_104`, `riemann_120`, and `riemann_744`.
- **Erdős's ternary conjecture (`erdos_ternary_15`, `erdos_ternary_14`):** Tristan Stérin and Damien Woods's 15-state machine (2021) and Tristan Stérin's 14-state machine (Oct 2026), with Lean 4 semantics proofs in this repository.
- **Brocard's problem (`brocard_27`):** a new 27-state machine (Nov 2026) with Lean 4 semantics proofs, after Joseph Jabbour and Ralph Razzouk's 51-state machine (Sept 2026), Charlie Reams's 61-state machine (Nov 2026) and a 43-state table without a machine-checked proof (May 2026).
- **Tao's Weak Collatz Conjecture (`weak_collatz_75`, `weak_collatz_41`, `weak_collatz_27`, `weak_collatz_17`, `weak_collatz_16`, `weak_collatz_15`):** a 75-state reference machine (improving on the unverified 124-state `bbchallenge` wiki machine) and five successive state reductions (`75 -> 41 -> 27 -> 17 -> 16 -> 15` states, `-80.00%` overall) with constructive Lean 4 semantics proofs in this repository.
- **Legendre's conjecture (`legendre_21`):** a new 21-state machine (Nov 2026) with Lean 4 semantics proofs, built on the primality test of `goldbach_21`, after Joseph Jabbour and Ralph Razzouk's 26-state machine (Sep 2026) and Charlie Reams's 44-state machine (Nov 2026).
- **Kurepa's left factorial conjecture (`kurepa_19`):** a new 19-state machine (Nov 2026) with Lean 4 semantics proofs, after Charlie Reams's 38-state machine (Oct 2026).
- **Oppermann's conjecture (`oppermann_22`):** a new 22-state machine (Nov 2026) with Lean 4 semantics proofs, built on the primality test of `goldbach_21`, after Joseph Jabbour and Ralph Razzouk's 28-state machine (Sep 2026) and Charlie Reams's 45-state machine (Nov 2026).
- **Lemoine's conjecture (`lemoine_25`):** a 25-state machine (Dec 2026) with Lean 4 semantics proofs, built on the 14-state primality kernel of `goldbach_19`, after Charlie Reams's 54-state machine (Nov 2026).

### 1. Goldbach's Conjecture (`goldbach`)

Searches even integers $2n \ge 4$ for a counterexample to Goldbach's conjecture (an even integer that cannot be written as the sum of two primes) and halts if and only if a counterexample exists.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2015 | CodeGolf (`user23013` / Aaronson announcement) | `27` | Hand-crafted unary trial-division counterexample search | Informal |
| 2016 | JaredCorduan (`gid3138251`) | `27` | Verified 27-state unary Goldbach machine | Informal |
| 2024 | Andrew Yao & Yijun Leng (`lengyijun/goldbach_tm`, `bbchallenge` wiki) | `25` | Merged initialization and primality test return paths (`goldbach_25`) | Lean 4 proof (`lengyijun/goldbach_tm`) |
| 2026 | Faldor & Firsching, using Gemini Argon (`goldbach_21`) | `21` | `L`-first partition enumeration (`stageCfgE`) + elimination of states `1, 8, 10, 17` | Lean 4 proofs ([`Cryptids/Goldbach21.lean`](Cryptids/Goldbach21.lean), [`Cryptids/Semantics/Goldbach.lean`](Cryptids/Semantics/Goldbach.lean)) |
| 2026 | Teruhashisama, assisted by Gemini-neon (`goldbach_19`) | `19` | 14-state single-zero-safe primality kernel + 5-state unified outer controller (`3`-step net-left-shift loop, `6`-step separator hop, `8`-step left bounce, `50`-step blank boot; `1.36x` faster than `goldbach_21` through `n = 300`) | Lean 4 proofs ([`Cryptids/Goldbach19.lean`](Cryptids/Goldbach19.lean), [`Cryptids/Semantics/Goldbach19.lean`](Cryptids/Semantics/Goldbach19.lean)) |

### 2. Zermelo-Fraenkel Set Theory Consistency (`zf`)

Enumerates deductions in a finite axiomatization of ZF (or metamath `set.mm` / Tarski minimal ZF encoding) and halts if and only if an inconsistency is derived.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2016 | Yedidia & Aaronson (Laconic compiler) | `7,910` | Laconic-compiled register machine for ZF consistency | Compiler pipeline |
| 2016 | Stefan O'Rear (`sorear/metamath-turing-machines`) | `748` | NQL-compiled Metamath `set.mm` verifier | Compiler pipeline |
| 2023 | Riebel | `745` | State-merging pass on O'Rear's 748-state machine | Informal |
| 2024 | Ridenour | `643` | Optimized NQL compilation + dead-branch pruning | Informal |
| 2025 | Andrew Wade ([`ajwade/turing_machine_explorer`](https://codeberg.org/ajwade/turing_machine_explorer), commit `33b30300`, `zf_432_wade.tm`) | `432` | Tarski minimal first-order ZF encoding (`zf_432`, `bbchallenge` benchmark) | Lean 4 proofs in this repo ([`Cryptids/Semantics/Zf.lean`](Cryptids/Semantics/Zf.lean)) |
| 2026 | Andrew Wade ([`ajwade/turing_machine_explorer`](https://codeberg.org/ajwade/turing_machine_explorer), commit `9c5c2e82`, Aug 2026) | `393` | Reworked register microcode (`00` moving marker), run-length dispatch, and axiom-order search (`69` framework + `324` decision DAG) | Lean 4 proofs in this repo ([`Cryptids/Zf393.lean`](Cryptids/Zf393.lean), [`Cryptids/Semantics/Zf393.lean`](Cryptids/Semantics/Zf393.lean)) |
| 2026 | Faldor & Firsching, using Gemini Argon (`zf_380`) | `380` | State reduction of `zf_393` (`393 -> 380`): 5-cell window invariant (`validState`), state merges, and non-destructive leftward bounce excursions (`1..9` steps) | Lean 4 proofs ([`Cryptids/Zf380.lean`](Cryptids/Zf380.lean), [`Cryptids/Semantics/Zf393.lean`](Cryptids/Semantics/Zf393.lean)) |
| 2026 | Jeff Ketchersid ([`jeff87654/busy-beaver`](https://github.com/jeff87654/busy-beaver), Oct 2026) | `335` | Compact ZF register machine | Coq / Rocq |
| 2026 | Mira ([`Mira-Cult`](https://github.com/Mira-Cult), machine, Sep 2026; `253` by `mira-emmy`) & Jeff Ketchersid ([`jeff87654/busy-beaver`](https://github.com/jeff87654/busy-beaver), Rocq proof, Oct 2026) | `254` / `253` | Compact ZF Hilbert calculus (Łukasiewicz single axiom, 4-tag Cantor coding, 9-register enumerator) | Axiom-free Rocq |
| 2026 | Vladimir Reshetnikov ([`VladimirReshetnikov/ProveIt`](https://github.com/VladimirReshetnikov/ProveIt), Oct 2026) | `244` / `243` | Compact ZF Hilbert calculus reductions with loop rotation (`Rotation244` / `Combined243`) | Rocq / Lean |
| 2026 | Elliot Glazer (`K230`, [`elliotglazer/k230-rocq`](https://github.com/elliotglazer/k230-rocq), Oct 2026) | `230` | Theory K single-schema set theory with primitive `b ∉ a` | Axiom-free Rocq + classical `PA` |
| 2026 | Vladimir Reshetnikov (`K215`, [`VladimirReshetnikov/ProveIt`](https://github.com/VladimirReshetnikov/ProveIt), Oct 2026) | `215` | Theory K / ZF reduction | Rocq |
| 2026 | Shivam Patel (`K211`, [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Logical_independence), Nov 2026) | `211` | Theory K / ZF reduction | Lean 4 |
| 2026 | James Chang (`ZF192`, [`jamesyc/BusyBeaver`](https://github.com/jamesyc/BusyBeaver), commit `bd3f7575`, Nov 2026, MIT license) | `192` | 3-command (`SHIFT`/`MP`/`AX`) 9-register enumerator, 7-state leftward-shifting arithmetic core, mod-3 `GO_HOME`, and contextual binary-tree DAG decoder | Lean 4 (`jamesyc/BusyBeaver`) |
| 2026 | James Chang (`ZF186`, [`jamesyc/BusyBeaver`](https://github.com/jamesyc/BusyBeaver/tree/main/ZF186), Nov 30, 2026) | `186` | Parallel reduction of `ZF192` (Nov 30 – Dec 2, 2026) | Lean 4 |
| 2026 | FireflySentinel (`ZF191`/`ZF189`/`ZF187`/`ZF185`, [`FireflySentinel/busy-beaver-llm-experiment`](https://github.com/FireflySentinel/busy-beaver-llm-experiment), Nov 30 – Dec 2, 2026) | `185` | Parallel state reductions of James Chang's `ZF192` (Nov 30 – Dec 2, 2026) | Lean 4 |
| 2026 | H. Hernan Moraldo, largely using Gemini 4 Neon (`zf_173`) | `173` | State reduction of `ZF192` (`192 -> 173`, proved halting-equivalent to `zf_380`, `380 -> 173`): 5-axiom `{→, ∀, ∉, ≠}` Hilbert system `C_NEQ + G_B2`, 0-state 7,334-step self-boot, and CP-SAT/LNS decoder merging | Constructive Lean 4 + `PAProvable` ([`Cryptids/Zf173.lean`](Cryptids/Zf173.lean), [`Cryptids/Semantics/Zf173.lean`](Cryptids/Semantics/Zf173.lean), [`Cryptids/Semantics/PA/Zf173.lean`](Cryptids/Semantics/PA/Zf173.lean)); [construction guide](artifacts/zf_173/README.md) |

In parallel on NF-family foundations (distinct from direct `ZF`), R. Gutin & E. Glazer constructed a 184-state `NF + Cantorian Sets` machine ([`wlad-svennik/notes/tree/main/nf-cs-bb184`](https://github.com/wlad-svennik/notes/tree/main/nf-cs-bb184), Dec 2, 2026; yielding a conditional `184` bound for `ZF` assuming `Con(NF+CS)`), alongside pure Quine `NF` machines (`NF_173` → `NF_161`, strictly weaker than `ZF`).

### 3. Riemann Hypothesis (`riemann`)

Enumerates positive integers $n$ and tests an elementary arithmetic inequality equivalent to the Riemann Hypothesis across all $n \ge 1$.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2016 | Matiyasevich, O'Rear & Aaronson (`riemann_744_sorear.tm`) | `744` | NQL-compiled Matiyasevich–Schoenfeld harmonic-LCM checker (`riemann_744`) | Lean 4 proofs in this repo ([`Cryptids/Semantics/Riemann.lean`](Cryptids/Semantics/Riemann.lean)) |
| 2026 | Joseph M. Shunia ([`arXiv:2609.30306`](https://arxiv.org/abs/2609.30306), Sept 2026) | `120` | 5-register self-sieving recurrence + base-$n$ offset digit count via specialized `TMBuilder` backend | Lean 4 proofs in this repo ([`Cryptids/Riemann120.lean`](Cryptids/Riemann120.lean), [`Cryptids/Semantics/Riemann120.lean`](Cryptids/Semantics/Riemann120.lean)) |
| 2026 | Faldor & Firsching, using Gemini Argon (`riemann_104`) | `104` | State reduction of `riemann_120` (`120 -> 104`): 5-cell window de-merging (`+1`), dynamic-padding self-bootstrap (`-9`), and return-scanner & call-stack consolidation (`-8`) | Lean 4 proofs ([`Cryptids/Riemann104.lean`](Cryptids/Riemann104.lean), [`Cryptids/Semantics/Riemann120.lean`](Cryptids/Semantics/Riemann120.lean)) |
| 2026 | Vladislav Isenbaev, using GPT-6.1 Sol and Aleph Prover (`riemann_95`) | `95` | Retains the stage counter after `FOLD`, permutes the operand banks, and initializes in 3,634 steps | Lean 4 proofs ([`Cryptids/Riemann95.lean`](Cryptids/Riemann95.lean), [`Cryptids/Semantics/Riemann95.lean`](Cryptids/Semantics/Riemann95.lean)); [construction and proof guide](artifacts/riemann_95/README.md) |

### 4. Erdős's Ternary Conjecture (`erdos_ternary`)

`erdos_ternary_15` doubles a base-3 number on the tape and halts at the fourth power `2 ^ n` without a digit `2` in base `3` (counting `2 ^ 0`); `erdos_ternary_14` keeps `2 ^ n` in unary, reads its base-3 digits by repeated division by `3`, and halts at the third such power (counting from `2 ^ 1`). The conjecture (Erdős, 1979) is that `2 ^ 0`, `2 ^ 2`, and `2 ^ 8` are the only such powers.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2021 | Tristan Stérin & Damien Woods ([`arXiv:2107.12475`](https://arxiv.org/abs/2107.12475), [`tcosmo/bbsim`](https://github.com/tcosmo/bbsim) `machines/powers_of_two_15_2.txt`) | `15` | 5-state, 4-symbol machine (reverse-ternary doubling, scan for a `2`, counter of exceptions) compiled to 2 symbols (`0 → ba`, `1 → ab`, `2 → aa`, `# → bb`) | Pen-and-paper proof in the paper; Lean 4 proofs in this repo by Daniel Veljjanoski, with Claude (Anthropic) as assistant ([`Cryptids/ErdosTernary15.lean`](Cryptids/ErdosTernary15.lean), [`Cryptids/Semantics/ErdosTernary15.lean`](Cryptids/Semantics/ErdosTernary15.lean)) |
| 2026 | Tristan Stérin ([bbchallenge Discord](https://discord.com/channels/960643023006490684/1561295445312151622/1562203343114473472), Oct 2026; [Cryptids wiki](https://wiki.bbchallenge.org/w/index.php?title=Cryptids&oldid=9722)) | `14` | Keeps `2 ^ n` in unary and reads its base-3 digits by repeated division by `3`, with one `0` marking the quotient; doubles the block in place and counts exceptions | Lean 4 proofs in this repo by Daniel Veljjanoski, with Claude (Anthropic) as assistant ([`Cryptids/ErdosTernary14.lean`](Cryptids/ErdosTernary14.lean), [`Cryptids/Semantics/ErdosTernary14.lean`](Cryptids/Semantics/ErdosTernary14.lean)) |

### 5. Brocard's Problem (`brocard`)

Enumerates `n = 8, 9, …` and halts if and only if `n! + 1` is a perfect square for some such `n`, i.e. if Brocard's problem (Brocard 1876, 1885; Ramanujan 1913) has a solution beyond `n = 4, 5, 7`. Erdős conjectured that there is none; none exists for `n ≤ 10^12` (Matson 2017). `brocard_27` keeps `n! / 8` in unary, since `n! + 1 = m^2` forces `m = 2k + 1` and `n! / 8 = k (k + 1) / 2`, and tests it for triangularity by subtracting `1, 2, 3, …`. William Gasarch's SIGACT News Open Problems Column ([vol. 57, no. 3, Sept 2026](https://doi.org/10.1145/3848065.3848068), Open Problem 6.2) asks to improve the 43-state count and reports Jonathan Brown's conjecture that about 30 states may suffice; `brocard_27` improves the count to 27.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2026 | Gurpreet Tandi, Josue Gonzalez-Hendrix & Jonathan Brown ([`arXiv:2605.20215`](https://arxiv.org/abs/2605.20215), May 2026) | `≤ 43` (claimed) | Unary factorial, square test by subtracting odd numbers; the state count is an upper bound obtained by merging states, with the table in the appendix | None |
| 2026 | Joseph Jabbour & Ralph Razzouk ([`ralphrazzouk/busybeaver`](https://github.com/ralphrazzouk/busybeaver) `problems/brocard/`, Sept 2026; paper *The Busy Beaver Rank of Arithmetical Statements* in the same repository) | `51` | Hand-built machine with a guard for `n ≥ 8` (the repair of a withdrawn 50-state design); the repository also has compiled 114- and 98-state machines | Lean 4 proof in `busybeaver` (`BBRank.Brocard51.halts_iff_not_brocard`) |
| 2026 | Charlie Reams ([`calr3/tinycryptids`](https://github.com/calr3/tinycryptids) `brocard/`, Nov 2026) | `61` | 98-state hand design (unary factorial by copying, odd-number square test, 7-round warm-up) merged to 61 states by exact SAT | Lean 4 proof in `tinycryptids` (`TM.Brocard.M61.halts_iff`, core Lean) |
| 2026 | Daniel Veljjanoski, with Claude (Anthropic) as assistant (`brocard_27`) | `27` | Triangularity test of `n! / 8` with a free `+1` per wrap (the blank beyond the chunk block acts as its hole), in-place multiply with the counter grown by one cell at each round start, a residue gate (`n! / 8 ≡ 0 (mod 4)` exactly for `n ≥ 8`) as the warm-up gate, and no start state (the state that begins a test starts the loop on the blank tape, which then builds the test of round `4` itself) | Lean 4 proofs ([`Cryptids/Brocard27.lean`](Cryptids/Brocard27.lean), [`Cryptids/Semantics/Brocard27.lean`](Cryptids/Semantics/Brocard27.lean)) |

### 6. Tao's Weak Collatz Conjecture (`weak_collatz`)

Searches for a nontrivial positive integer cycle of the shortcut Collatz / Terras map $T(n) = n/2$ (even $n$), $(3n + 1)/2$ (odd $n$) outside $\{1, 2\}$ (Steiner 1977; Böhm & Sontacchi 1978; Eliahou 1993; Tao 2019; `ccchallenge.org`). While divergent Collatz trajectories ($\exists x,\; \forall k,\; T^k(x) \neq 1$) are $\Sigma_2^0$ and cannot be semi-decided by blank-tape halting without an oracle, nontrivial cycles are $\Sigma_1^0$, making Weak Collatz the exact blank-tape halting half of the Collatz Conjecture.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2024 | `bbchallenge` wiki ([Larger Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids#Larger_Cryptids)) | `124` | Cantor-paired `(x, j)` cycle search | None (unverified) |
| 2026 | `weak_collatz_75` (this repository) | `75` | Eliminates Cantor pairing via constructive finite pigeonhole on cycle maximum $M \ge 3$ ($1 \le j \le M - 2$); shared even/odd `terras` evaluator and mismatch restoration | Constructive Lean 4 proofs ([`Cryptids/WeakCollatz75.lean`](Cryptids/WeakCollatz75.lean), [`Cryptids/Semantics/WeakCollatz75.lean`](Cryptids/Semantics/WeakCollatz75.lean)) |
| 2026 | `weak_collatz_41` (this repository) | `41` | State reduction of `weak_collatz_75` (`75 -> 41`): outer-left counter eliminating the unbounded `0^(g + 2)` gap, zero-gap in-place `terras` hole-shifter, local `2p` comparison/restoration, 1-pass triple-build, and 6-step blank-tape start (`81/81` active cells visited) | Constructive Lean 4 proofs ([`Cryptids/WeakCollatz41.lean`](Cryptids/WeakCollatz41.lean), [`Cryptids/Semantics/WeakCollatz41.lean`](Cryptids/Semantics/WeakCollatz41.lean)); [construction guide](artifacts/weak_collatz_41/README.md) |
| 2026 | `weak_collatz_27` (this repository) | `27` | State reduction of `weak_collatz_41` (`41 -> 27`; `75 -> 41 -> 27`): eliminates the step-counter block `1^c` via zero-counter cycle-maximum dovetailing (`y = 1` and `z > x` aborts proved terminating by constructive pigeonhole), reuses `restCfg` to split `1^(2(x + 1))` into stage `x + 1`, and warms up from the blank tape in 0 extra states (`53/53` active cells visited) | Constructive Lean 4 proofs ([`Cryptids/WeakCollatz27.lean`](Cryptids/WeakCollatz27.lean), [`Cryptids/Semantics/WeakCollatz27.lean`](Cryptids/Semantics/WeakCollatz27.lean)); [construction guide](artifacts/weak_collatz_27/README.md) |
| 2026 | `weak_collatz_17` (this repository) | `17` | State reduction of `weak_collatz_27` (`27 -> 17`; `75 -> 41 -> 27 -> 17`): replaces `1^x 0 1^y` with the single-separator popcount conservation law `d + y = x` (`0^∞ 1^d [0] 1^y 0^∞`), eliminating comparison, restoration, and stage-doubling loops altogether, with 1-step blank-tape boot (`33/33` active cells visited) | Constructive Lean 4 proofs ([`Cryptids/WeakCollatz17.lean`](Cryptids/WeakCollatz17.lean), [`Cryptids/Semantics/WeakCollatz17.lean`](Cryptids/Semantics/WeakCollatz17.lean)); [construction guide](artifacts/weak_collatz_17/README.md) |
| 2026 | `weak_collatz_16` (this repository) | `16` | State reduction of `weak_collatz_17` (`17 -> 16`; `75 -> 41 -> 27 -> 17 -> 16`): proves constructively that every nontrivial cycle maximum is even (`even_of_stageHalts`), enumerating only even stages `x = 2, 4, 6, ...` (`x ↦ x + 2`) to eliminate the abort-trim state, with zero-state blank-tape boot (`31/31` active cells visited) | Constructive Lean 4 proofs ([`Cryptids/WeakCollatz16.lean`](Cryptids/WeakCollatz16.lean), [`Cryptids/Semantics/WeakCollatz16.lean`](Cryptids/Semantics/WeakCollatz16.lean)); [construction guide](artifacts/weak_collatz_16/README.md) |
| 2026 | `weak_collatz_15` (this repository) | `15` | State reduction of `weak_collatz_16` (`16 -> 15`; `75 -> 41 -> 27 -> 17 -> 16 -> 15`): replaces inward parity-squeezing with a Parity-Back + Left-to-Right Pair-Eater architecture under the shifted conservation law `d + n = x - 1` (`n = y - 1`, zero-state `y = 2` abort, 1-step odd decrement, 6-step blank-tape boot, `29/29` active cells visited by step `93`) | Constructive Lean 4 proofs ([`Cryptids/WeakCollatz15.lean`](Cryptids/WeakCollatz15.lean), [`Cryptids/Semantics/WeakCollatz15.lean`](Cryptids/Semantics/WeakCollatz15.lean)); [construction guide](artifacts/weak_collatz_15/README.md) |

### 7. Legendre's Conjecture (`legendre`)

Tests `1, 2, 3, …` for primality in the intervals `n^2, …, n^2 + 2n` and halts if and only if some interval with `n ≥ 1` holds no prime, i.e. if Legendre's conjecture (one of Landau's four problems, 1912) is false: some `n ≥ 1` has no prime strictly between `n^2` and `(n + 1)^2`.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2026 | Joseph Jabbour and Ralph Razzouk ([`ralphrazzouk/busybeaver`](https://github.com/ralphrazzouk/busybeaver/tree/master/problems/legendre) `problems/legendre/`, Sep 2026) | `29` → `26` | Hand design: the 18-state primality test of the 25-state Goldbach machine, a count of the numbers left in the interval that halts at zero, a jump to the next interval at the first prime, and a copy loop that rebuilds the count (two cells per cell of a growing block); 26 states by identifying states that are never read on the same symbol, two states with equal rows, and a new start | Lean 4 proofs with Mathlib in `busybeaver` (`BBRank.Legendre29.halts_iff_not_legendre`, `BBRank.Legendre26.halts_iff_not_legendre`) |
| 2026 | Charlie Reams ([`calr3/tinycryptids`](https://github.com/calr3/tinycryptids/tree/main/legendre) `legendre/`, Nov 2026; a sieve variant `legendre-sieve/` has 45 states) | `44` | 71-state hand design reduced to 44 states: trial division by a mod walk with two holes, an interval register of `2n + 3` cells with a hole marking the position, a flag set by a prime | Lean 4 proof in `tinycryptids` (`TM.Legendre.M44.halts_iff`) |
| 2026 | Daniel Veljjanoski, with Claude (Anthropic) as assistant (`legendre_21`) | `21` | The trial-division test of `goldbach_21` (16 of its states, 7 cells changed) and five more states: a walker area of `2n` ones whose hole moves one cell per number, a flag set by the first prime of the interval (which is tested twice, moving the separator one cell), a halt when the hole reaches the left end with the flag clear; the start runs through the loop's own states | Lean 4 proofs ([`Cryptids/Legendre21.lean`](Cryptids/Legendre21.lean), [`Cryptids/Semantics/Legendre21.lean`](Cryptids/Semantics/Legendre21.lean)) |

### 8. Kurepa's Left Factorial Conjecture (`kurepa`)

Tests every `n > 2` for `n ∣ !n` (or an equivalent condition), where `!n = 0! + 1! + ⋯ + (n - 1)!` is the left factorial, and halts if and only if Kurepa's conjecture is false: some `n > 2` divides `!n` (equivalently, some odd prime `p` divides `!p`).

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2026 | Charlie Reams ([`calr3/tinycryptids`](https://github.com/calr3/tinycryptids/tree/main/kurepa) `kurepa/`, Oct 2026) | `47` → `38` | 47-state hand design reduced to 38 states by exact SAT state merging: `n`, the sum `!n + n + 1`, `n!` and copies of `n!` in unary; the test `n ∣ !n` for every `n ≥ 3` by a hole walking the sum while a second hole steps cyclically through the cells of `n`; the merge by filling a marker | Lean 4 proof in `tinycryptids` (`TM.Kurepa.M38.halts_iff`) |
| 2026 | Daniel Veljjanoski, with Claude (Anthropic) as assistant (`kurepa_19`) | `19` | The same scheme with half factorials: the test `2 S ∣ !S` for every `S ≥ 2`, which makes `S = 2` no exception and `11 0 11 0 1` the first tape; the hole of the sum starts on the marker, so the test and the merge are one walk; the copy loop of `brocard_27` for the multiplication; a 21-state loop reduced to an 18-state loop with one start state by a computer search (delete a state, redirect, change at most two cells) | Lean 4 proofs ([`Cryptids/Kurepa19.lean`](Cryptids/Kurepa19.lean), [`Cryptids/Semantics/Kurepa19.lean`](Cryptids/Semantics/Kurepa19.lean)) |

### 9. Oppermann's Conjecture (`oppermann`)

Tests `0, 1, 2, …` for primality along the blocks between consecutive quarter-squares `⌊j²/4⌋` (a block is a half-interval of the conjecture together with its first number, which is not prime) and halts if and only if Oppermann's conjecture is false: some `n ≥ 2` has no prime strictly between `n^2 - n` and `n^2`, or none strictly between `n^2` and `n^2 + n`.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2026 | Joseph Jabbour and Ralph Razzouk ([`ralphrazzouk/busybeaver`](https://github.com/ralphrazzouk/busybeaver/tree/master/problems/oppermann) `problems/oppermann/`, Sep 2026) | `29` → `28` | Hand design: the 18-state primality test of the 25-state Goldbach machine, a count of the numbers left in the interval that halts at zero, a jump to the next interval at the first prime, and a copy loop that rebuilds the count (one cell per two cells of a growing block); 28 states by identifying two states that are never read on the same symbol and a new start | Lean 4 proofs with Mathlib in `busybeaver` (`BBRank.Oppermann29.halts_iff_not_oppermann`, `BBRank.Oppermann28.halts_iff_not_oppermann`) |
| 2026 | Charlie Reams ([`calr3/tinycryptids`](https://github.com/calr3/tinycryptids/tree/main/oppermann) `oppermann/`, Nov 2026) | `45` | 74-state hand design reduced to 45 states by exact SAT state merging: trial division by a mod walk, an interval register whose hole moves two cells per number and that grows by one cell per interval, a flag set by a prime | Lean 4 proof in `tinycryptids` (`TM.Oppermann.M45.halts_iff`) |
| 2026 | Daniel Veljjanoski, with Claude (Anthropic) as assistant (`oppermann_22`) | `22` | The trial-division test of `goldbach_21` (16 of its states, 7 cells changed) and six more states: a walker area of `j - 1` ones whose hole moves two cells per number, a flag set by the first prime of the block, a halt when the hole reaches the left end with the flag clear (one number later for blocks of even index); no rebuild between blocks, and the start runs through the loop's own states | Lean 4 proofs ([`Cryptids/Oppermann22.lean`](Cryptids/Oppermann22.lean), [`Cryptids/Semantics/Oppermann22.lean`](Cryptids/Semantics/Oppermann22.lean)) |

### 10. Lemoine's Conjecture (`lemoine`)

Searches odd integers `n ≥ 7` along candidate decompositions `p + 2q = n` (`1 ≤ p` odd, `2 ≤ q`) on tape `0 1^(p+1) 0 1^(q+1) 0` and halts if and only if Lemoine's conjecture is false: some odd integer `n ≥ 7` cannot be written as `p + 2q` with `p` and `q` prime.

| Year | Authors / Source | States (`(Q, 2)`) | Construction / Reduction Method | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| 2026 | Charlie Reams ([`calr3/tinycryptids`](https://github.com/calr3/tinycryptids/tree/main/lemoine) `lemoine/`, Nov 2026) | `54` | Hand design reduced by exact SAT state merging | Lean 4 proof in `tinycryptids` (`TM.Lemoine.M54.halts_iff`) |
| 2026 | Anas Elghoudane, with Gemini as assistant (`lemoine_25`) | `25` | 14-state single-zero-safe primality kernel of `goldbach_19` (`states 0..13` under `0 ↔ 7` permutation) with a 4-state composite controller and shared left-rewind (`(p, q) → (p - 2, q + 1)`, halting in 2 steps at `(2, 0)` when `p = 1`) and 5-state double-prime advance (`(p, q) → (p + 2q - 2, 2)`), with 74-step blank-tape boot to `(3, 2)` | Lean 4 proofs ([`Cryptids/Lemoine25.lean`](Cryptids/Lemoine25.lean), [`Cryptids/Semantics/Lemoine25.lean`](Cryptids/Semantics/Lemoine25.lean)) |
