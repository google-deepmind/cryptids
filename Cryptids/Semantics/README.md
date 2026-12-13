# Formal Semantics of Conjecture Turing Machines (`Cryptids/Semantics/`)

This directory contains formal Lean 4 proofs connecting the Turing machines in `Cryptids/` to the
mathematical conjectures they encode, along with full provenance and attribution for the underlying
constructions.

---

## 1. Goldbach's Conjecture ([`Goldbach.lean`](./Goldbach.lean))

### Main Theorems

In [`Cryptids/Semantics/Goldbach.lean`](./Goldbach.lean), we define Goldbach's
conjecture in standard mathematical terms on top of Mathlib's `Nat.Prime`:

```lean
def GoldbachConjecture : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q
```

and prove that both the 25-state baseline machine `reference` (`goldbach_25`) and the 21-state
compressed machine `candidate` (`goldbach_21`) halt on the blank tape if and only if Goldbach's
conjecture is false:

```lean
theorem halts_reference_iff_not_goldbach :
    Halts reference ↔ ¬ GoldbachConjecture

theorem halts_candidate_iff_not_goldbach :
    Halts candidate ↔ ¬ GoldbachConjecture
```

### Provenance and Attribution

1. **Original 27-state (26-state reachable) Goldbach Turing machine (2016)**
   - **Author**: Anonymous (`gist.github.com/anonymous/a64213f391339236c2fe31f8749a0df6`),
     popularized by Scott Aaronson and the Busy Beaver Challenge community
     ([bbchallenge Cryptids wiki](https://wiki.bbchallenge.org/wiki/Cryptids)).
2. **25-state optimization and first Lean 4 verification (`goldbach_25`, 2024)**
   - **Author**: Yijun Leng ([`github.com/lengyijun/goldbach_tm`](https://github.com/lengyijun/goldbach_tm), Apache-2.0 License).
   - Yijun Leng compressed the 26-state machine to 25 states (`goldbach_25`, which is the
     `reference` machine in [`Cryptids/Goldbach21.lean`](../Goldbach21.lean)) and gave the first
     Lean 4 formalization proving that the 25-state machine halts iff Goldbach's conjecture is
     false.
3. **21-state reduction and halting-equivalence proof (`goldbach_21`, 2026)**
   - **Authors**: Maxence Faldor and Moritz Firsching, using Gemini Argon ([`Cryptids/Goldbach21.lean`](../Goldbach21.lean)).
   - Compressed the machine to 21 states (`candidate`, eliminating states `1, 8, 10, 17` via
     `L`-first partition enumeration `stageCfgE`) and proved
     `Halts candidate ↔ Halts reference`.
4. **This formalization ([`Cryptids/Semantics/Goldbach.lean`](./Goldbach.lean))**
   - **Authors**: Maxence Faldor and Moritz Firsching, using Gemini Argon.
   - Written from scratch directly on top of the symbolic execution lemmas in
     [`Cryptids/Goldbach21.lean`](../Goldbach21.lean) (no code copied from external repositories),
     proving `Halts reference ↔ ¬ GoldbachConjecture` and combining it with `candidate_equivalent`
     to obtain `Halts candidate ↔ ¬ GoldbachConjecture`.
5. **19-state reduction and semantics ([`Cryptids/Goldbach19.lean`](../Goldbach19.lean), [`Cryptids/Semantics/Goldbach19.lean`](./Goldbach19.lean), 2026)**
   - **Author**: `Teruhashisama`, assisted by **Gemini-neon**.
   - Compresses `goldbach_21` to 19 states (`21 → 19`; `25 → 21 → 19` overall) via a 14-state
     single-zero-safe primality kernel and a 5-state unified outer controller (`50`-step blank
     boot), proving `candidate_fewer_states` with zero axioms (`[]`), `candidate_equivalent`
     constructively (`["propext", "Quot.sound"]`, zero `Classical.choice`), and
     `Halts candidate ↔ ¬ GoldbachConjecture`.

### Proof Architecture

The proof decomposes the execution of `reference` into five layers:

1. **Canonical Configurations (`cfg0`, `cfg6`, `cfg11`, `cfgExit`)**:
   Represents the machine's unary tape state at the four checkpoints of each primality test and
   partition search.
2. **Inner Division Loop (`cfg11_drain`)**:
   Shows that State `11` drains the remaining unary block `r` while maintaining the counter sum
   `A + B = k + 1` and the divisibility invariant `(k + 2) ∣ B + m + 2`, deciding whether the
   trial divisor `d = k + 2` divides `p = k + 4 + r'`.
3. **Trial Division Loop (`cfg6_eval`)**:
   By induction on `r`, proves that State `6` reaches `cfgExit` with boolean flag
   `decide (NoFactorFrom k (k + 3 + r))`.
4. **Primality Test (`cfg0_eval`)**:
   Combines `p = 1`, `p = 2`, and `p ≥ 3` with Mathlib's `Nat.prime_def_lt'` to prove that
   `cfg0 is_right q p` reaches `cfgExit is_right (decide (Nat.Prime p)) q p`.
5. **Goldbach Partition Search & Multi-Stage Equivalence (`stage_advance`, `stage_halt`)**:
   Shows that stage `w` (`stageCfg w = cfg0 true (2 * w + 2) 1`, testing partitions of `2 * w + 4`)
   advances to `stageCfg (w + 1)` if `2 * w + 4` is a sum of two primes, and halts at State `19`
   otherwise.

---

## 2. Riemann Hypothesis ([`Riemann.lean`](./Riemann.lean) & [`Riemann/`](./Riemann/))

### Main Theorems

In [`Cryptids/Semantics/Riemann.lean`](./Riemann.lean) and its submodules under
[`Cryptids/Semantics/Riemann/`](./Riemann/), together with [`Cryptids/Semantics/Riemann120.lean`](./Riemann120.lean),
we connect the 744-state baseline machine (`riemann_744`), Shunia's 120-state machine
(`riemann_120`), and its 104-state reduction (`riemann_104`) to Mathlib's `RiemannHypothesis`
(`Mathlib.NumberTheory.LSeries.RiemannZeta`):

```lean
theorem halts_riemann744_iff_exists_counterexample :
    ConjectureMachines.Halts Machines.riemann744 ↔ ∃ x : ℕ, MatiyasevichRiemannCounterexample x

theorem exists_counterexample_iff_not_riemannHypothesis :
    (∃ x : ℕ, MatiyasevichRiemannCounterexample x) ↔ ¬ RiemannHypothesis

theorem halts_riemann744_iff_not_riemannHypothesis :
    ConjectureMachines.Halts Machines.riemann744 ↔ ¬ RiemannHypothesis

theorem halts_riemann120_iff_not_riemannHypothesis :
    Halts riemann120 ↔ ¬ RiemannHypothesis

theorem halts_candidate_iff_not_riemannHypothesis :
    Halts ConjectureMachines.Riemann104.candidate ↔ ¬ RiemannHypothesis
```

The [95-state reduction](../Riemann95.lean) and [80-state reduction](../Riemann80.lean) (`95 → 80`, `-15` states) have the same unconditional criterion:

```lean
-- ConjectureMachines.Riemann95.Semantics
theorem halts_candidate_iff_not_riemannHypothesis :
    Halts ConjectureMachines.Riemann95.candidate ↔ ¬ RiemannHypothesis

-- ConjectureMachines.Riemann80.Semantics
theorem halts_candidate_iff_not_riemannHypothesis :
    Halts ConjectureMachines.Riemann80.candidate ↔ ¬ RiemannHypothesis
```

The [proof guide](../ReductionSupport/Riemann95/README.md) explains the changed
stage representation, physical operand permutation, exact blank initializer, and
connection to the existing 104-state theorem.

Here `MatiyasevichRiemannCounterexample (x : ℕ) : Prop` is the elementary integer inequality tested
at stage $x > 253$ by the compiled NQL program `riemann.nql`:

```lean
def harmNum : ℕ → ℕ
  | 0 => 0
  | n + 1 => harmNum n * (n + 1) + n.factorial

def MatiyasevichRiemannCounterexample (x : ℕ) : Prop :=
  253 < x ∧
  let lcm := (Finset.Icc 1 x).lcm id
  let a := (harmNum lcm - lcm.factorial * x) ^ 2
  let b := lcm.factorial ^ 2
  let c := harmNum x ^ 4 * x
  let d := x.factorial ^ 4
  b * c < a * d
```

Over $\mathbb{Q}$ and $\mathbb{R}$, since $\operatorname{harmNum}(n) / n! = H_n = \sum_{k=1}^n 1/k$
(`Mathlib`'s `harmonic n`), the cross-multiplied integer inequality $b \cdot c < a \cdot d$ is
equivalent to (`matiyasevichRiemannCounterexample_iff_harmonic`,
`matiyasevichRiemannCounterexample_iff_sqrt_lt`):

$$x > 253 \;\wedge\; \sqrt{x}\, H_x^2 < H_{\operatorname{lcm}(1, \dots, x)} - x.$$

### Provenance and Attribution

1. **744-state Riemann Hypothesis Turing machine (`riemann_744`, 2016)**
   - **Authors**: Yuri Matiyasevich, Scott Aaronson, and Stefan O'Rear
     ([`sorear/metamath-turing-machines`](https://github.com/sorear/metamath-turing-machines/tree/master/machines/2016-riemann-matiyasevich-aaronson-744),
     `riemann.nql`, `riemann.subs`, and `compiler/framework.py`).
   - Built on Lowell Schoenfeld's explicit bound for Chebyshev's $\psi(x)$ under the Riemann
     Hypothesis ([*Math. Comp.* **30** (1976), 337–360](https://doi.org/10.1090/S0025-5718-1976-0457374-X)),
     Erhard Schmidt's oscillation theorem ([*Math. Ann.* **57** (1903), 195–204](https://doi.org/10.1007/BF01444344)),
     and Jeffrey Lagarias's harmonic-number criterion ([*Amer. Math. Monthly* **109** (2002), 534–543](https://doi.org/10.1080/00029890.2002.11919883)).
2. **This formalization ([`Cryptids/Semantics/Riemann.lean`](./Riemann.lean) & [`Cryptids/Semantics/Riemann/`](./Riemann/))**
   - **Authors**: Maxence Faldor and Moritz Firsching, using Gemini Argon.
   - See also [`Cryptids/Semantics/Riemann120.lean`](./Riemann120.lean) and [`Cryptids/Riemann104.lean`](../Riemann104.lean) for Joseph M. Shunia's 120-state machine (`riemann_120`, 2026) and its 104-state reduction (`riemann_104`).

---

### Proof Architecture

The formalization separates the discrete verification of the 744-state Turing machine and its
16-register NQL program (**Part I**) from the number-theoretic and real-analytic equivalence with
`RiemannHypothesis` (**Part II**).

```
Halts Machines.riemann744 (riemann_744)
  │
  │  Layer 1 + Layer 2: halts_reference_iff_regHalts (0 sorry)
  │  (Cryptids/Semantics/Riemann/Gadgets.lean & Dispatcher.lean)
  ▼
RegHalts (16-register NQL machine, 1,540 active instructions)
  │
  │  Layer 3: regHalts_iff_exists_counterexample
  │  (Cryptids/Semantics/Riemann/RegisterMachine.lean)
  ▼
∃ x : ℕ, MatiyasevichRiemannCounterexample x
  │
  │  Part II: exists_counterexample_iff_not_riemannHypothesis
  │  (Cryptids/Semantics/Riemann/Analytic.lean)
  ▼
¬ RiemannHypothesis (Mathlib.NumberTheory.LSeries.RiemannZeta)
```

#### Part I: Turing Machine ↔ Elementary Counterexample (`halts_reference_iff_exists_counterexample`)

In `compiler/framework.py`, the 744-state machine `reference` (`riemann_744`) simulates a
16-register counter machine with an 11-bit program counter (`0 ≤ pc < 2048`, with active program
`0 ≤ pc ≤ 1539`).

##### Layer 1: Canonical Tape Layout & Primitive Gadgets ([`Riemann/Gadgets.lean`](./Riemann/Gadgets.lean), `0 sorry`s)

1. **Canonical Tape Layout (`entryCfg`, `postPcCfg`)**:
   At State `0` (`!ENTRY`), the tape to the right of the head consists of:
   - An **11-bit binary Program Counter** `pcBits 11 pc` in big-endian order ($b_{10}, b_9, \dots, b_0$).
   - A **two-zero fence** `[0, 0]`.
   - A **bank of unary registers** `regs : List ℕ`, where each register value $r \in \mathbb{N}$ is
     encoded as $r + 1$ ones followed by a single zero delimiter (`encodeReg r = 1^{r+1} ++ [0]`).
   We prove `entryCfg_zero_nil : entryCfg 0 [] = init`, showing that the blank tape `init` is the
   exact canonical entry configuration for `pc = 0` and zero initialized registers (`regs = []`).
2. **Return Scan Gadgets (`return1_scan_regs`, `return2_scan_regs`)**:
   After modifying register $k$, the head returns leftward across registers $k, k-1, \dots, 0$ and
   the `[0, 0]` fence:
   - States `565`/`566` (`return.0`/`return.1`) scan left to State `9` (`dispatch.0.carry`),
     preparing to add $+1$ to `pc`.
   - States `567`/`568` (`return2.0`/`return2.1`) scan left to State `524` (`nextstate_2`), which
     steps over bit $b_0$ to State `11` (`dispatch.1.carry`), preparing to add $+2$ to `pc`.
3. **11-Bit Ripple-Carry PC Adder (`dispatch_from_9_entryCfg`, `dispatch_from_524_entryCfg`)**:
   States `9..29, 12, 13` sweep left across the 11 bits of `pc`, propagating the binary carry bit
   and landing at `entryCfg (pc + 1) regs` (from State `9`) or `entryCfg (pc + 2) regs` (from
   State `524`).
4. **Primitive Register Gadgets (`reg_init_eval`, `reg_incr_eval`, `reg_decr_eval`)**:
   Starting from `postPcCfg q pc regs` (with the head on the first `0` of the `[0, 0]` fence after
   scanning the 11-bit PC):
   - **`reg_init_eval` (`q = 32`)**: Scans right to the first double-zero at the end of `regs`,
     writes `1` to append a new register initialized to `0`, and returns to
     `entryCfg (pc + 1) (regs ++ [0])`.
   - **`reg_incr_eval` (`q = regIncrState k`, $0 \le k < 16$)**: Counts $k$ register-delimiter `0`s
     while shifting the suffix `regs[k..]` right by 1 cell via a 2-state shift gadget
     (`States 569..570`) to insert an extra `1` into register $k$, returning to
     `entryCfg (pc + 1) (regs.set k (regs[k] + 1))`.
   - **`reg_decr_eval` (`q = regDecrState k`, $0 \le k < 16$)**: Counts $k$ register-delimiter `0`s
     to reach register $k$. If `regs[k] = 0` (a single `1` followed by `0`), it leaves the tape
     unchanged and returns via `State 566` to `entryCfg (pc + 1) regs`. If `regs[k] > 0`, it shifts
     the suffix `regs[k..]` left by 1 cell via `States 33..35` (`uninit`) to delete one `1` and
     returns via `State 568` to `entryCfg (pc + 2) (regs.set k (regs[k] - 1))`.

##### Layer 2: BDD Instruction Dispatcher & Halting Simulation ([`Riemann/Dispatcher.lean`](./Riemann/Dispatcher.lean), `0 sorry`s)

1. **Bounded-Window Symbolic Evaluator (`WinState`, `winStep_sound`, `winRunToEntry_sound`)**:
   In `entryCfgR pc R`, the 13 tape cells `0 :: pcBits 11 pc ++ [0, 0]` precede the register tape
   `R : ListBlank (Fin 2)`. Any execution that stays within the first 12 cells (before the second
   `0` of the `[0, 0]` fence) is completely independent of `R`. We formalize a finite-window state
   `WinState` with a 1-step runner `winStep` and prove its soundness for arbitrary `R : ListBlank (Fin 2)`.
2. **Complete 2,048-Entry Instruction Decoder (`program : ℕ → Instr`, `allPcs_valid`)**:
   Decodes the 339-state binary decision tree (`State 0 → 523 → ...`), jump chains (`States 36..183`),
   and `noop` chains (`States 524..532`) into an explicit instruction table `program : ℕ → Instr`
   (`.initReg`, `.incr k`, `.decr k`, `.jump target`, `.halt`), and verifies all 2,048 11-bit PC
   paths via a single kernel `decide` proof (`allPcs_valid`).
3. **Reachable Invariant & Halting Equivalence (`RegInv`, `halts_reference_iff_regHalts`)**:
   Establishes the reachable invariant `RegInv c` (`c.pc < 16 ∧ c.regs.length = c.pc` during register
   allocation, and `16 ≤ c.pc < 1540 ∧ c.regs.length = 16` thereafter) and proves both forward and
   backward halting simulations between `reference` and the abstract 16-register machine (`RegHalts`).

##### Layer 3: Verification of the 16-Register NQL Machine ([`Riemann/RegisterMachine.lean`](./Riemann/RegisterMachine.lean))

Verifies the 1,540-instruction register program compiled from `riemann.nql` (`riemann.subs`):

- **Register Allocation & Bootstrap (`PC 0..38`)**: Allocates 16 registers (`r0..r15`) and initializes
   $x = r_2 = 253$ (`254` at the start of the first main loop iteration).
- **Parametric Arithmetic Subroutines (`0 sorry`s)**:
  - `exec_transfer1`, `exec_transfer2`, `exec_transfer3`: Destructive additive transfers
    $d_i \mathrel{+}= s,\; s \gets 0$.
  - `exec_copy_add`: Non-destructive register addition $d \mathrel{+}= s$ using a temporary register.
  - `exec_mul_loop`: Nested multiplication loop $d_1 \mathrel{+}= s_1 \cdot s_2$.
  - `exec_decr_pair_le`, `exec_decr_pair_gt`: Paired decrement loop comparing two registers.
  - `exec_div_loop`, `exec_sub_loop`: Euclidean division/remainder and saturating subtraction loops.
- **Main Counterexample Search Loop (`PC 38..1539`)**:
  For each $x = 254, 255, \dots$:
  1. Computes $L_x = \operatorname{lcm}(1, \dots, x)$ iteratively via $\operatorname{lcm}(L_{x-1}, x)$
     using trial division (`PC 44..256`).
  2. Unrolls 254 decrements to enforce $x > 253$ (`PC 268..780`).
  3. Computes $\operatorname{harmNum}(L_x)$ and $L_x!$ (`PC 780..946`), then forms
     $a = (\operatorname{harmNum}(L_x) - L_x!\, x)^2$ and $b = (L_x!)^2$ (`PC 946..1104`).
  4. Computes $\operatorname{harmNum}(x)$ and $x!$ (`PC 1104..1274`), then forms
     $c = \operatorname{harmNum}(x)^4 \cdot x$ and $d = (x!)^4$ (`PC 1274..1474`).
  5. Evaluates $b \cdot c < a \cdot d$ (`PC 1474..1539`), halting at `PC = 1539` if the inequality
     holds (`MatiyasevichRiemannCounterexample x`) and looping back to `PC = 38` for $x + 1$
     otherwise.

#### Part II: Elementary Counterexample ↔ Riemann Hypothesis ([`Riemann/Analytic.lean`](./Riemann/Analytic.lean))

1. **Chebyshev's $\psi(x)$ and $\operatorname{lcm}(1, \dots, x)$ (`0 sorry`s)**:
   Using Mathlib's `Chebyshev.psi` and `Nat.log_lcmUpto_eq_sum_mangoldt`, we prove:
   ```lean
   theorem psi_eq_log_lcmUpTo (x : ℕ) :
       Chebyshev.psi (x : ℝ) = Real.log (lcmUpTo x : ℝ)

   theorem exp_psi_eq_lcmUpTo (x : ℕ) :
       Real.exp (Chebyshev.psi (x : ℝ)) = (lcmUpTo x : ℝ)
   ```
2. **Harmonic–Logarithmic & Euler–Mascheroni Reduction (`0 sorry`s)**:
   Using `Mathlib.NumberTheory.Harmonic.Bounds` and `Mathlib.NumberTheory.EulerMascheroni`, we prove:
   - `psi_add_eulerMascheroniConstant_lt_harmonic_lcmUpTo`:
     $\psi(x) + \gamma < H_{\operatorname{lcm}(1, \dots, x)}$ for all $x \ge 1$.
   - `harmonic_lcmUpTo_lt_psi_add_two_thirds`:
     $H_{\operatorname{lcm}(1, \dots, x)} < \psi(x) + \tfrac{2}{3}$ for all $x \ge 254$.
   - `not_matiyasevichRiemannCounterexample_of_schoenfeldPsiBound`:
     Proves with `0 sorry`s that Schoenfeld's bound
     $|\psi(x) - x| \le \sqrt{x}\,(\log x)^2 / (8\pi)$ implies
     `¬ MatiyasevichRiemannCounterexample x` because
     $$H_{L_x} - x < \psi(x) - x + \tfrac{2}{3} < \sqrt{x}\,(\log x)^2 < \sqrt{x}\, H_x^2.$$
   - `matiyasevichRiemannCounterexample_of_sqrt_mul_one_add_log_sq_le_psi_sub`:
     Proves with `0 sorry`s that $\psi(x) - x \ge \sqrt{x}\,(1 + \log x)^2$ for $x > 253$ implies
     `MatiyasevichRiemannCounterexample x` because
     $$\sqrt{x}\, H_x^2 \le \sqrt{x}\,(1 + \log x)^2 \le \psi(x) - x < H_{L_x} - x.$$
3. Analytic number theory — Schmidt's oscillation theorem & Schoenfeld's explicit bound (`0 sorry`s):
   Both classical analytic number theory theorems connecting `RiemannHypothesis` (zeros of $\zeta(s)$)
   to Chebyshev's $\psi(x)$ are fully formalized with **zero `sorry`s**:
   - `not_riemannHypothesis_imp_exists_psi_sub_ge_sqrt_mul_one_add_log_sq`
     ([`Riemann/Schmidt.lean`](./Riemann/Schmidt.lean), `0 sorry`s):
     Formalizes Schmidt's (1903) oscillation theorem via Landau's (1905) real-analytic Mellin
     positivity method (`Mathlib.Analysis.Complex.TaylorSeries`, Tonelli's theorem `lintegral_tsum`,
     and the identity theorem on half-planes `{s : ℂ | σ < s.re}`), showing that if
     `¬ RiemannHypothesis`, there exists $x > 253$ with
     $\psi(x) - x \ge \sqrt{x}\,(1 + \log x)^2$.
   - `riemannHypothesis_imp_schoenfeldPsiBound`
     ([`Riemann/DigammaBinet.lean`](./Riemann/DigammaBinet.lean),
      [`Riemann/HorizontalBounds.lean`](./Riemann/HorizontalBounds.lean),
      [`Riemann/WeightedStieltjes.lean`](./Riemann/WeightedStieltjes.lean),
      [`Riemann/VonMangoldtCount.lean`](./Riemann/VonMangoldtCount.lean), and
      [`Riemann/ExplicitLarge.lean`](./Riemann/ExplicitLarge.lean), `0 sorry`s):
     Proves that under `RiemannHypothesis`, $|\psi(x) - x| \le \sqrt{x}\,(\log x)^2 / (8\pi)$ for all
     $x > 253$ by combining:
     - Unconditional Chebyshev/numeric bounds for $253 < x \le 6000$ (`Analytic.lean`),
     - Binet / Euler–Maclaurin formula for $\psi_0(z) = \Gamma'(z)/\Gamma(z)$ and vertical line
       estimates along $\operatorname{Re}(s) = -1/4$ (`DigammaBinet.lean`),
     - Local zero counting, symmetric zero-free heights, and Borel–Carathéodory + functional
       equation horizontal segment bounds (`HorizontalBounds.lean`),
     - Smoothed Perron integral for $\psi_1(x) = \int_0^x \psi(t)\,dt$, rectangle residue theorem
       on $[-1/4, 2] \times [-U, U]$, and multiplicity-weighted Stieltjes integration by parts
       (`WeightedStieltjes.lean`),
     - Fourth-order Euler–Maclaurin `quarticKernel` identity, zero-free region $|\operatorname{Im}(\rho)| > 6$,
       and Jensen multiplicity bound $N_w(t) \le \frac{16}{5} t \log t + \frac{11}{5} t$ for $t \ge 6$
       (`VonMangoldtCount.lean`), and
     - Large-$x$ explicit assembly for $x \ge 5000$ (`ExplicitLarge.lean`).

---

## 3. ZF Set Theory Consistency ([`Zf.lean`](./Zf.lean) & [`Zf/`](./Zf/), `0 sorry`s)

### Main Theorems

In [`Cryptids/Semantics/Zf.lean`](./Zf.lean) and its six submodules under
[`Cryptids/Semantics/Zf/`](./Zf/) (~7,000 lines total, **zero `sorry`s**), we formalize both:
1. O'Rear's Tarski $S_2$ + Metamath ZF Hilbert system `ZFProvable` (`ZFInconsistent := ZFProvable (zfMem 0 0)`) and its full soundness in Mathlib's cumulative hierarchy `ZFSet.{0}` ([`Zf/Soundness.lean`](./Zf/Soundness.lean)), and
2. The exact 20-clause deductive system `WadeZFProvable` (`WadeZFInconsistent := WadeZFProvable (zfMem 0 0)`) enumerated by Andrew Wade's `zf_432_wade.tm` (`Machines.zf432`), proving with **zero `sorry`s** that the 432-state baseline (`zf_432`) halts on the blank tape if and only if `WadeZFInconsistent` holds, while Wade's August 2026 393-state machine (`zf_393`), its 380-state reduction (`zf_380`) in [`Cryptids/Semantics/Zf393.lean`](./Zf393.lean), and the 173-state machine (`zf_173`) in [`Cryptids/Zf173.lean`](../Zf173.lean) and [`Cryptids/Semantics/Zf173.lean`](./Zf173.lean) halt if and only if `ZFInconsistent` holds (and hence never halt in `ZFSet.{0}`; see [`Cryptids/Semantics/Zf173/README.md`](./Zf173/README.md)):

```lean
theorem halts_zf432_iff_wadeZFInconsistent :
    ConjectureMachines.Halts Machines.zf432 ↔ WadeZFInconsistent

theorem halts_zf393_iff_zfInconsistent :
    ConjectureMachines.Halts zf393 ↔ ZFInconsistent

theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf380.candidate ↔ ZFInconsistent

theorem ConjectureMachines.Zf173.Semantics.halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf173.candidate ↔ ZFInconsistent

theorem zfProvable_sound_zfSet (φ : ZFFormula) (h : ZFProvable φ.code)
    (v : ℕ → ZFSet.{0}) : φ.Holds v

theorem not_zfInconsistent : ¬ ZFInconsistent
```

### Foundational Note: `Con(ZF)` in Lean and Constructive Equivalence

Care is required when interpreting a Lean theorem of type `Halts M ↔ ZFInconsistent`:

1. **Why classical Lean vacuously satisfies `Halts M ↔ ZFInconsistent` for any non-halting machine:**
   Lean's type theory is proof-theoretically stronger than first-order $\mathrm{ZF}$. Using `Classical.choice` and Mathlib's cumulative hierarchy `ZFSet.{0} : Type 1`, [`Zf/Soundness.lean`](./Zf/Soundness.lean) proves `not_zfInconsistent : ¬ ZFInconsistent` inside Lean itself (and deduces `not_halts_zf393` and `not_halts_candidate`). Moreover, as noted by Elliot Glazer and formalized in Lean 4 by Mario Carneiro ([`digama0/ConZF`](https://github.com/digama0/ConZF), *"CIC + EM $\vdash$ Con(ZF): the consistency of ZF in type theory with excluded middle and no choice"*), Lean's Calculus of Inductive Constructions (`CIC`) plus Excluded Middle alone (or `¬¬ ∀ p : Prop, p ∨ ¬p`, via large elimination of `Acc`) proves $\operatorname{Con}(\mathrm{ZF})$ without `Classical.choice`, `propext`, or `Quot.sound`. Consequently, if `Classical.choice` (which yields Excluded Middle together with `propext` and `Quot.sound` by Diaconescu's theorem) or `not_zfInconsistent` is allowed, **any** provably non-halting machine—such as the 1-state machine `0R0 0R0` that moves right forever—vacuously satisfies the bare material biconditional `Halts M ↔ ZFInconsistent` (`False ↔ False`).
2. **Zero-axiom specification & constructive proof-search equivalence (enforced by `comparator`):**
   To eliminate quotient axioms from the specification layer itself and rule out classical shortcuts through `Classical.choice`, `Classical.em`, or `not_zfInconsistent`:
   - **Quotient-free, zero-axiom specification (`comparator/zero_axioms.json`, `permitted_axioms = []`):** `ConjectureMachines.ListBlank` represents half-tapes concretely as canonical blank-trimmed lists (`structure ListBlank (Γ : Type*) [Inhabited Γ] where ofTrimmed ::`, `Challenge.lean`, `Cryptids/Machines.lean`), so `ListBlank`, `Tape`, `Halts`, `Machine`, `BundledMachine`, `PAProvable`, all twenty `candidate_fewer_states` theorems, and syntactic `PA` consistency (`Semantics.PA.not_paProvable_false`) depend on **zero axioms (`[]`)**.
   - **Constructive equivalences (`comparator/constructive.json`, `permitted_axioms = ["propext", "Quot.sound"]`):** **Nineteen** state-reduction halting equivalences (`Goldbach21.candidate_equivalent`, `Goldbach19.candidate_equivalent`, `Zf380.candidate_equivalent`, `Zf173.candidate_equivalent`, `Riemann104.candidate_equivalent`, `Riemann95.candidate_equivalent`, `Riemann80.candidate_equivalent`, `ErdosTernary14.candidate_equivalent`, `Brocard26.candidate_equivalent`, `Brocard23.candidate_equivalent`, `Brocard22.candidate_equivalent`, `Kurepa18.candidate_equivalent`, `WeakCollatz41.candidate_equivalent`, `WeakCollatz27.candidate_equivalent`, `WeakCollatz17.candidate_equivalent`, `WeakCollatz16.candidate_equivalent`, `WeakCollatz15.candidate_equivalent`, `Lemoine24.candidate_equivalent`, `CatalanMersenne16.candidate_equivalent`), **all four** ZF machine-to-proof-search equivalences (`Zf393.halts_zf393_iff_zfInconsistent`, `Zf380.Semantics.halts_candidate_iff_zfInconsistent`, `Zf173.Semantics.halts_candidate_iff_zfInconsistent`, `Semantics.Zf.halts_zf432_iff_wadeZFInconsistent`), $\Sigma_1^0$ `PA` standard-model adequacy (`paHalts_holds_iff_halts`, `paZFInconsistent_holds_iff_zfInconsistent`), `Brocard27.halts_brocard27_iff_exists_square`, `Brocard26.Semantics.halts_candidate_iff_exists_square`, `Brocard23.Semantics.halts_candidate_iff_exists_square`, `Brocard22.Semantics.halts_candidate_iff_exists_square`, the `WeakCollatz{75,41,27,17,16,15}` nontrivial-cycle and Böhm–Sontacchi Diophantine equivalences, `Legendre21.halts_legendre21_iff_exists_gap`, `Kurepa19.halts_kurepa19_iff_exists_dvd`, `Kurepa18.Semantics.halts_candidate_iff_exists_dvd`, `Oppermann22.halts_oppermann22_iff_exists_gap`, `Legendre20.halts_legendre20_iff_exists_gap`, `Oppermann21.halts_oppermann21_iff_exists_gap`, `Lemoine25.halts_lemoine25_iff_exists_counterexample`, `Lemoine24.Semantics.halts_candidate_iff_exists_counterexample`, `CatalanMersenne18.halts_catalanMersenne18_iff_exists_composite`, and `OddPerfect24.halts_oddPerfect24_iff_exists_divisorSum` (69 theorems total) are proved **constructively in Lean** with **zero `Classical.choice`, zero Excluded Middle, and zero Markov's Principle**:
   - **Forward completeness (`ZFInconsistent → Halts M`):** Given a finite derivation tree `d : ZFProvable (zfMem 0 0)`, structural induction extracts an explicit step count `s` and halting configuration `c` with `nSteps M s init = some c ∧ step M c = none` (no `by_contra` / unbounded search).
   - **Backward soundness (`Halts M → ZFInconsistent`):** Given `h : Halts M`, constructive induction along `StateTransition.evalInduction'` extracts the finite execution trace from `init` and decodes a valid `ZFProvable (zfMem 0 0)` derivation.
   - **Comparator gate:** [`comparator/zero_axioms.json`](../../comparator/zero_axioms.json) (`[]`), [`comparator/constructive.json`](../../comparator/constructive.json), [`comparator/zf_380.json`](../../comparator/zf_380.json), [`comparator/zf_173_constructive.json`](../../comparator/zf_173_constructive.json), [`comparator/goldbach_21.json`](../../comparator/goldbach_21.json), [`comparator/goldbach_19_reduction.json`](../../comparator/goldbach_19_reduction.json), [`comparator/riemann_104.json`](../../comparator/riemann_104.json), [`comparator/riemann_95_reduction.json`](../../comparator/riemann_95_reduction.json), [`comparator/riemann_80_reduction.json`](../../comparator/riemann_80_reduction.json), [`comparator/weak_collatz_41_reduction.json`](../../comparator/weak_collatz_41_reduction.json), [`comparator/weak_collatz_27_reduction.json`](../../comparator/weak_collatz_27_reduction.json), [`comparator/weak_collatz_17_reduction.json`](../../comparator/weak_collatz_17_reduction.json), [`comparator/weak_collatz_16_reduction.json`](../../comparator/weak_collatz_16_reduction.json), and [`comparator/weak_collatz_15_reduction.json`](../../comparator/weak_collatz_15_reduction.json) (`["propext", "Quot.sound"]`) enforce these axiom bounds in CI, automatically rejecting any proof that invokes `Classical.choice` (including `not_zfInconsistent` in [`Zf/Soundness.lean`](./Zf/Soundness.lean) or `Classical.em` + [`digama0/ConZF`](https://github.com/digama0/ConZF)).
3. **Metamathematical scope — Lean's type theory, `PA`/`ZF` internalization, and `ZF`-independence:**
   Care must also be taken not to conflate a constructive Lean theorem `Halts M ↔ ZFInconsistent` with a formal proof of $\mathrm{ZF}$-independence:
   - **Strength of constructive Lean (`CIC` vs. `PA`/`ZF`):** Even without `Classical.choice` or Excluded Middle, Lean's Calculus of Inductive Constructions provides constructions absent from first-order $\mathrm{PA}$ and $\mathrm{ZF}$—an impredicative `Prop`, inductive families (`ZFProvable`, `Acc`, `PSet`), and a predicative universe hierarchy `Type u` (already strong enough to validate Zermelo set theory, and whether axiom-free `CIC` itself proves $\operatorname{Con}(\mathrm{ZF})$ remains an open question; see [`digama0/ConZF`](https://github.com/digama0/ConZF)). An axiom check in Lean therefore blocks classical `Con(ZF)` shortcuts, rather than restricting reasoning to $\mathrm{PA}$ or $\mathrm{ZF}$.
   - **Internalizing the reduction inside first-order `PA` (`PAProvable`):** Our constructive Lean proofs of `ZFInconsistent → Halts M` and `Halts M → ZFInconsistent` establish a meta-level correspondence in Lean. To formulate and verify object-level provability inside weak first-order arithmetic—whose consistency strength is strictly below $\mathrm{ZF}$, so it cannot trivialize $\operatorname{Con}(\mathrm{ZF})$—Section 6 ([`Cryptids/Semantics/PA/`](./PA/)) deeply embeds first-order Peano Arithmetic (`PATerm`, `PAFormula`, `PAProvable`), proves zero-axiom syntactic consistency (`not_paProvable_false : ¬ PAProvable .bot`), proves constructive standard-model adequacy of the $\Sigma_1^0$ encodings `paHalts M` and `paZFInconsistent` (`paHalts_holds_iff_halts`, `paZFInconsistent_holds_iff_zfInconsistent`), and internalizes the entire verification of `zf_393`, `zf_380`, and `zf_173` inside `PAProvable` (`paProvable_halts_zf380_iff_zf393`, `paProvable_halts_zf393_iff_zfInconsistent`, `paProvable_halts_zf380_iff_zfInconsistent`, `paProvable_halts_zf173_iff_zf380`, and `paProvable_halts_zf173_iff_zfInconsistent`; `zf_432` is not yet internalized in `PA`). Note why these five `PAProvable` theorems live in the classical `comparator` gates (`pa_semantics.json`, `all.json`) rather than `constructive.json`: instead of constructing raw Hilbert proof trees directly, we carry out the argument in an arbitrary first-order model `[PAModel M]` via `PAM.ind1` and reflect to syntactic `PAProvable` via Gödel–Henkin completeness (`paProvable_iff_holdsIn_all_models`), whose Henkin–Lindenbaum maximal consistent extension uses `Classical.choice`. Using `Classical.choice` in the meta-proof does not create a `Con(ZF)` shortcut here because the conclusion `PAProvable ((paHalts M).iff paZFInconsistent)` asserts syntactic derivability inside weak first-order `PA` (which cannot prove `¬ paZFInconsistent` if `ZF` is consistent).
   - **Assumptions required for both directions of `ZF`-independence:** Even once $\mathrm{ZF} \vdash \ulcorner \operatorname{Halts}(M) \leftrightarrow \neg\operatorname{Con}(\mathrm{ZF}) \urcorner$ is established, $\operatorname{Con}(\mathrm{ZF})$ alone yields only **one** direction of independence: $\mathrm{ZF} \nvdash \neg\ulcorner\operatorname{Halts}(M)\urcorner$ (by Gödel's Second Incompleteness Theorem). Ruling out the **other** direction, $\mathrm{ZF} \vdash \ulcorner\operatorname{Halts}(M)\urcorner$ (since $\mathrm{ZF} + \neg\operatorname{Con}(\mathrm{ZF})$ can still be consistent when $\mathrm{ZF}$ is consistent), requires $\operatorname{Con}(\mathrm{ZF} + \operatorname{Con}(\mathrm{ZF}))$—for example $\Sigma_1$-soundness ($1$-consistency) of $\mathrm{ZF}$, as assumed in Yedidia & Aaronson (2016).

### Formal Discovery of the `B6a` Register-Restoration Bug in `zf_432_wade.tm`

During the formal verification of `main().0..134` in [`Zf/Subroutines.lean`](./Zf/Subroutines.lean),
we discovered that the baseline Turing machine `baselines/sources/zf_432_wade.tm` was compiled from
Andrew Wade's `zf2.py` prior to his August 31, 2025 bugfix commit `10fcf152b3`
(*"Bugfix for B6a where correct variables were not being restored"*):

- In `zf_432_wade.tm`, `main().n_140.1` (State `299`) transitions on `0` to State `403`
  (`while_decnz(scratch1, 3.param1.inc).0`) instead of State `407`
  (`while_decnz(scratch1, 3.param3.inc).0`).
- Consequently, during the first distinctness check (`param1 ≠ param3`) of Clause 9 (`B6a`),
  `param3` is drained into `param1` (`param1 := p1 + p3, param3 := 0`), so the second check
  compares `param2` against `param3 = 0` (`p2 ≠ 0` instead of `p2 ≠ p3`), and subsequent clauses
  (`ac = 10..17`) see `param1 = p1 + p3` and `param3 = 0`.
- `WadeZFProvable` ([`Zf/RegisterMachine.lean`](./Zf/RegisterMachine.lean)) captures the exact
  20-clause deductive system enumerated by `zf_432_wade.tm`, while `ZFProvable`
  ([`Zf/Soundness.lean`](./Zf/Soundness.lean)) captures O'Rear's `zf2.nql` / Wade's post-`10fcf152b3`
  Hilbert system and proves its soundness in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`).

### Provenance and Attribution

1. **Tarski's minimal substitution-free first-order system $S_2$ (1965) & `zf2.nql` (2016–2017)**
   - **Authors**: Alfred Tarski (*Z. Math. Logik Grundlag. Math.* **11** (1965), 207–230);
     Stefan O'Rear and CatIsFluffy ([`sorear/metamath-turing-machines`](https://github.com/sorear/metamath-turing-machines),
     `zf2.nql`).
2. **432-state ZF Turing machine (`zf_432_wade.tm`, 2025)**
   - **Author**: Andrew Wade ([`ajwade/turing_machine_explorer`](https://codeberg.org/ajwade/turing_machine_explorer),
     `zf2.py` and `TMBuilder.py`).
3. **This formalization ([`Cryptids/Semantics/Zf.lean`](./Zf.lean) & [`Cryptids/Semantics/Zf/`](./Zf/))**
   - **Authors**: Maxence Faldor and Moritz Firsching, using Gemini Argon.
   - See also [`Cryptids/Semantics/Zf393.lean`](./Zf393.lean) and [`Cryptids/Zf380.lean`](../Zf380.lean) for Wade's 393-state machine (`zf_393`, 2026) and its 380-state reduction (`zf_380`).
4. **173-state ZF consistency machine (`zf_173`, 2026)**
   - **Upstream base (`ZF192`)**: James Chang ([`jamesyc/BusyBeaver`](https://github.com/jamesyc/BusyBeaver), commit `bd3f7575`, MIT license; third-party VM modules isolated in [`third_party/jamesyc_busybeaver/`](../../third_party/jamesyc_busybeaver/README.md)).
   - **Author (`zf_173`)**: H. Hernan Moraldo, largely using Gemini 4 Neon.
   - Reduces `ZF192` (`192 → 173`, and `380 → 173` vs. `zf_380`) via a 5-axiom `{→, ∀, ∉, ≠}` Hilbert system `C_NEQ + G_B2`, 0-state 7,334-step self-boot, and CP-SAT/LNS decoder merging, with constructive Foundation-free equiconsistency (`Halts candidate ↔ ZFInconsistent` using only `["propext", "Quot.sound"]`) and full `PAProvable` internalization; see [`Cryptids/Semantics/Zf173/README.md`](./Zf173/README.md) and [`artifacts/zf_173/README.md`](../../artifacts/zf_173/README.md).

### Proof Architecture

```
Halts Machines.zf432 (zf_432_wade.tm)
  │
  │  Layer 1 + Layer 1b + Layer 2: halts_reference_iff_zfRegHalts_unconditional (0 sorry)
  │  (Cryptids/Semantics/Zf/Gadgets.lean, Boot.lean, Dispatcher.lean)
  ▼
ZfRegHalts (11-register call-stack machine, 336-state decision tree)
  │
  │  Layer 3b: zfRegHalts_iff_mainLoopHalts (0 sorry)
  │  (Cryptids/Semantics/Zf/Subroutines.lean)
  ▼
MainLoopHalts (zf_432_wade.tm outer proof-enumeration loop)
  │
  │  Layer 3: mainLoopHalts_iff_wadeZFInconsistent (0 sorry)
  │  (Cryptids/Semantics/Zf/RegisterMachine.lean)
  ▼
WadeZFInconsistent (WadeZFProvable (zfMem 0 0))

ZFProvable (zfMem 0 0) (ZFInconsistent, O'Rear's zf2.nql / post-10fcf152b3 Hilbert system)
  │
  │  Part II: zfProvable_sound_zfSet & not_zfInconsistent (0 sorry)
  │  (Cryptids/Semantics/Zf/Soundness.lean)
  ▼
False (via Mathlib.SetTheory.ZFC.Basic, ZFSet.mem_irrefl)
```

1. **Part II — Gödel Numbering, Hilbert System, & Soundness in `ZFSet.{0}` ([`Zf/Soundness.lean`](./Zf/Soundness.lean), `0 sorry`s)**:
   Proves the Cantor pairing bijection `cantorUnpair (cantorPair x y) = (x, y)`, defines a total
   well-founded Tarski satisfaction predicate `zfHolds : ℕ → (ℕ → ZFSet.{u}) → Prop` on all natural
   numbers `n : ℕ`, and proves soundness of all 19 constructors of `ZFProvable` (`moot`, `mp`,
   `gen`, `b1..b8c`, `ext`, `rep`, `pow`, `uni`, `inf`) in `ZFSet.{0}`.
2. **Layer 1 & 1b — Tape Layout, Bootstrapping, & Register Gadgets ([`Zf/Gadgets.lean`](./Zf/Gadgets.lean) & [`Zf/Boot.lean`](./Zf/Boot.lean), `0 sorry`s)**:
   Proves that starting from `init = ⟨0, default⟩`, `reference` executes all 8 exponential rounds
   of `0a.boot1.A..E` (2,133,492 steps) and 1,909 cycles of `0b.boot2` to reach the canonical root
   configuration `zfRootCfg 3821 [] (List.replicate 1909 0)` at `main().0` (State `126`), and
   verifies the two-pass unary register increment (`stage3_inc_pass2`) and conditional decrement
   (`stage3_decnz_pass2_zero`, `stage3_decnz_pass2_pos`) gadgets.
3. **Layer 2 — Call-Stack Decision-Tree Dispatcher ([`Zf/Dispatcher.lean`](./Zf/Dispatcher.lean), `0 sorry`s)**:
   Verifies the 336-state unary call-stack decision tree (`States 96..431`), proves universal
   tree-walk soundness (`walkTape_sound`) and stack-bound invariance (`validStack`), and establishes
   the lockstep halting bisimulation `halts_reference_iff_zfRegHalts : Halts reference ↔ ZfRegHalts`.
4. **Layer 3 & 3b — 11-Register Machine, Subroutines, & Wff-Stack Verification ([`Zf/RegisterMachine.lean`](./Zf/RegisterMachine.lean) & [`Zf/Subroutines.lean`](./Zf/Subroutines.lean), `0 sorry`s)**:
   Verifies all 336 decision-tree subroutine states (`while_decnz`, `pair`, `unpair`, `cparam`,
   `if_eq`, `select`, and the 61 composite RPN formula subroutines) and all 135 steps of the outer
   `main()` spine (`main().0..134`), proving `zfRegHalts_iff_mainLoopHalts : ZfRegHalts ↔ MainLoopHalts`
   and `mainLoopHalts_iff_wadeZFInconsistent : MainLoopHalts ↔ WadeZFInconsistent`.

---

## 4. Shunia's 120-State Riemann Hypothesis Machine ([`Riemann120.lean`](./Riemann120.lean) & [`Riemann120/`](./Riemann120/))

In [`Cryptids/Riemann120.lean`](../Riemann120.lean) and [`Cryptids/Semantics/Riemann120.lean`](./Riemann120.lean)
(with submodules [`Backend.lean`](./Riemann120/Backend.lean), [`Program.lean`](./Riemann120/Program.lean),
[`Analytic.lean`](./Riemann120/Analytic.lean), [`VonMangoldt.lean`](./Riemann120/VonMangoldt.lean),
and [`Bridge.lean`](./Riemann120/Bridge.lean)), we formalize Joseph M. Shunia's 120-state binary
Turing machine (`riemann_120`, [`arXiv:2609.30306`](https://arxiv.org/abs/2609.30306), September 2026):

```lean
theorem halts_riemann120_iff_not_riemannHypothesis :
    Halts riemann120 ↔ ¬ RiemannHypothesis
```

1. **Layer 1 (`Riemann120.lean` & `Riemann120/Backend.lean`)**: Proves the 5-cell window invariant
   quotienting `riemann121` (`121` states) onto `riemann120` (`120` states), the 89,775,610-step blank-tape
   bootstrap to `main.0`, the moving `00` register-selection invariant across all 5 registers
   `[m, j, x, f, v]`, and the lockstep simulation `Halts riemann120 ↔ RhRegHalts`.
2. **Layer 2 (`Riemann120/Program.lean`)**: Verifies all subroutines of `riemann121` (`move`, `fold`,
   `transform`, `twice`, `divide`, `product_step`, `seed_deficit`, `digits`, `halve`, `width`,
   `compare`), the self-sieving identity $A_n = n! \prod_{p \le n} p$, and
   `RhRegHalts ↔ ∃ n ≥ 2, ShuniaCounterexample n`.
3. **Layer 3 (`Riemann120/Analytic.lean`, `Riemann120/VonMangoldt.lean`, & `Riemann120/Bridge.lean`)**:
   Proves the Stirling/Chebyshev identity connecting `shuniaProd n` to $\vartheta(n)$, the
   one-sided Landau Mellin continuation theorem (`¬ RH → ∃ n ≥ 2, ShuniaCounterexample n`), the
   elementary Chebyshev verification for $2 \le n \le 21{,}845$, and the sharp circle-average
   Jensen bound (`a_rvM = 3/4`) closing all $n \ge 21{,}846$ under `RiemannHypothesis`.

---

## 5. Wade's 393-State ZF Consistency Machine ([`Zf393.lean`](./Zf393.lean) & [`Zf393/`](./Zf393/))

In [`Cryptids/Zf393.lean`](../Zf393.lean) and [`Cryptids/Semantics/Zf393.lean`](./Zf393.lean)
(with submodules [`Backend.lean`](./Zf393/Backend.lean) and [`Program.lean`](./Zf393/Program.lean)),
we formalize Andrew Wade's 393-state binary Turing machine (`zf_393`,
[`ajwade/turing_machine_explorer`](https://codeberg.org/ajwade/turing_machine_explorer) commit
`9c5c2e82`, August 2026):

```lean
theorem halts_zf393_iff_zfInconsistent :
    Halts zf393 ↔ ZFInconsistent

theorem not_halts_zf393 :
    ¬ Halts zf393
```

1. **Layer 1 (`Zf393.lean` & `Zf393/Backend.lean`)**: Verifies the 39,773-step blank-tape bootstrap,
   the moving `00` selector (`1.sel`), self-cleaning unary register gadgets (`1.inc`, `1.decnz`,
   `3.<reg>.inc/decnz`), root overflow into `default`, and `Halts zf393 ↔ Layer1.Zf393RegHalts`.
2. **Layer 2 & 3 (`Zf393/Program.lean` & `Zf393.lean`)**: Verifies all 324 control-DAG states
   (`69..392`), the 125-step outer `main()` spine (`99..223`), and soundness & completeness against
   O'Rear's `ZFProvable` (`Layer2.Zf393RegHalts ↔ ZFInconsistent`), yielding unconditional
   non-halting (`not_halts_zf393`) via `Cryptids.Semantics.Zf.not_zfInconsistent`.

---

## 6. First-Order Peano Arithmetic Metatheory & Internalized `ZF` Reductions ([`PA.lean`](./PA.lean) & [`PA/`](./PA/), `0 sorry`s)

To state and verify object-level first-order Peano Arithmetic ($\mathrm{PA}$) provability statements
inside Lean without relying on Lean's ambient type-theoretic strength, [`Cryptids/Propositions.lean`](../Propositions.lean)
and [`Challenge.lean`](../../Challenge.lean) deeply embed first-order $\mathcal{L}_{\mathrm{PA}} = \{0, S, +, \times\}$
terms (`PATerm`), positive formulas (`PAFormula`), the 25-clause Hilbert system `PAProvable`, and
closed $\Sigma_1^0$ sentences `paHalts M` and `paZFInconsistent`.

In [`Cryptids/Semantics/PA.lean`](./PA.lean) and its submodules ([`PA/Syntax.lean`](./PA/Syntax.lean),
[`PA/Adequacy.lean`](./PA/Adequacy.lean), [`PA/Completeness.lean`](./PA/Completeness.lean),
[`PA/Arithmetic.lean`](./PA/Arithmetic.lean), [`PA/Zf380.lean`](./PA/Zf380.lean),
[`PA/Zf393/Backend.lean`](./PA/Zf393/Backend.lean),
[`PA/Zf393/Program.lean`](./PA/Zf393/Program.lean),
[`PA/Zf393/Soundness.lean`](./PA/Zf393/Soundness.lean), and
[`PA/Zf173.lean`](./PA/Zf173.lean) / [`PA/Zf173/`](./PA/Zf173/), and
[`PA/Zf157.lean`](./PA/Zf157.lean) / [`PA/Zf157/`](./PA/Zf157/)), we prove the eleven [`Challenge.lean`](../../Challenge.lean)
target theorems audited via [`comparator/pa_semantics.json`](../../comparator/pa_semantics.json)
(the first three also constructive in [`comparator/constructive.json`](../../comparator/constructive.json)),
together with the internal Gödel–Henkin completeness theorem `paProvable_iff_holdsIn_all_models`
(`PAModel` is kept outside `Challenge.lean` so the trusted specification stays purely syntactic, while
`comparator` transitively kernel-checks `paProvable_iff_holdsIn_all_models` via the five
`paProvable_halts_*` targets):

```lean
theorem not_paProvable_false :
    ¬ PAProvable .bot

theorem paHalts_holds_iff_halts {states : ℕ} [NeZero states] (M : Machine states 2)
    (v : ℕ → ℕ) : (paHalts M).Holds v ↔ ConjectureMachines.Halts M

theorem paZFInconsistent_holds_iff_zfInconsistent (v : ℕ → ℕ) :
    paZFInconsistent.Holds v ↔ ZFInconsistent

theorem paProvable_sound_nat (φ : PAFormula) (h : PAProvable φ) (v : ℕ → ℕ) :
    φ.Holds v

theorem paProvable_iff_holdsIn_all_models (φ : PAFormula) :
    PAProvable φ ↔ ∀ (M : Type) [PAModel M] (v : ℕ → M), PAFormula.HoldsIn v φ

theorem paProvable_halts_zf380_iff_zf393 :
    PAProvable ((paHalts Machines.zf380).iff (paHalts Machines.zf393))

theorem paProvable_halts_zf393_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf393).iff paZFInconsistent)

theorem paProvable_halts_zf380_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf380).iff paZFInconsistent)

theorem paProvable_halts_zf173_iff_zf380 :
    PAProvable ((paHalts Machines.zf173).iff (paHalts Machines.zf380))

theorem paProvable_halts_zf173_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf173).iff paZFInconsistent)

theorem paProvable_halts_zf157_iff_zf173 :
    PAProvable ((paHalts Machines.zf157).iff (paHalts Machines.zf173))

theorem paProvable_halts_zf157_iff_zfInconsistent :
    PAProvable ((paHalts Machines.zf157).iff paZFInconsistent)
```

1. **Models, Classical Soundness, & Constructive Consistency ([`PA/Syntax.lean`](./PA/Syntax.lean))**:
   Defines first-order $\mathcal{L}_{\mathrm{PA}}$-structures (`PAStructure M`) and Peano models
   (`PAModel M`), proves soundness of `PAProvable` in any `[PAModel M]` (`paProvable_sound`,
   specializing to `paProvable_sound_nat` on `ℕ`), and proves `not_paProvable_false` with **zero
   axioms (`[]`)** (audited in [`comparator/zero_axioms.json`](../../comparator/zero_axioms.json)
   and [`comparator/constructive.json`](../../comparator/constructive.json))
   via the Gödel–Gentzen negative translation (`PAFormula.NHolds`, translating `.or` and `.ex` via
   double negation so `PAProvable.dne` is constructively valid on `ℕ`).
2. **Constructive $\Sigma_1^0$ Standard-Model Adequacy ([`PA/Adequacy.lean`](./PA/Adequacy.lean))**:
   Uses Gödel's $\beta$-function (`paBetaEq`), symbolic Cantor-pairing DAGs (`PAZFTerm`, avoiding
   giant numeral expansions for `axInf`), and binary half-tape codes to prove
   `paHalts_holds_iff_halts` and `paZFInconsistent_holds_iff_zfInconsistent` constructively without
   `Classical.choice` or Markov's Principle (constructing $\beta$-witnesses via
   `Nat.chineseRemainderOfList`).
3. **Gödel–Henkin Completeness ([`PA/Completeness.lean`](./PA/Completeness.lean))**:
   Proves `paProvable_iff_holdsIn_all_models` via a single-pass enumerable Henkin–Lindenbaum chain
   (`henkinChain`), quotient term model `Quotient (HenkinSetoid h₀)`, and simultaneous variable
   renaming (`vsubst`), enabling `PAProvable` theorems to be proved semantically in an arbitrary
   `[PAModel M]`.
4. **Internal Arithmetic & Sequence Coding in `PAM M` ([`PA/Arithmetic.lean`](./PA/Arithmetic.lean))**:
   Develops discrete ordered-semiring arithmetic, Euclidean division, `mPow2`, Gödel's
   $\beta$-function sequence append/concatenation (`mBeta_snoc`, `mBeta_concat`), Cantor pairing
   (`mPair`/`mUnpair`), and semantic model bridges (`paHalts_holdsIn_iff`,
   `paZFInconsistent_holdsIn_iff`) inside arbitrary first-order `PAModel`s via first-order induction
   (`PAM.ind1`, `PAM.strong_ind1`).
5. **Internalized `zf_380 ↔ zf_393` State Reduction ([`PA/Zf380.lean`](./PA/Zf380.lean))**:
   Lifts the 39,753-step bootstrap equality (`Σ₁`-absoluteness) and 5-cell sliding-window
   lockstep simulation to arbitrary `PAM M`, proving `paProvable_halts_zf380_iff_zf393`.
6. **Internalized Layer 1–3 `zf_393` & `zf_380` Verification ([`PA/Zf393/Backend.lean`](./PA/Zf393/Backend.lean), [`PA/Zf393/Program.lean`](./PA/Zf393/Program.lean), & [`PA/Zf393/Soundness.lean`](./PA/Zf393/Soundness.lean))**:
   Internalizes the moving-`00` unary register backend (`mZfRootCfg`), all 324 control-DAG states
   and 20 reordered `ZF` axiom/rule clauses along the 125-step `main()` spine, and bidirectional
   soundness and completeness against `MZFInconsistent M`, yielding
   `paProvable_halts_zf393_iff_zfInconsistent` and `paProvable_halts_zf380_iff_zfInconsistent`.
7. **Internalized `zf_173` Verification ([`PA/Zf173.lean`](./PA/Zf173.lean) & [`PA/Zf173/`](./PA/Zf173/), H. Hernan Moraldo, largely using Gemini 4 Neon)**:
   Internalizes the `zf_173` bootstrap, `ZfThirdParty` contextual DAG VM enumerator simulation, and bidirectional
   Foundation-free syntactic equiconsistency (`MZFInconsistent M ↔ CInconsistentA (PAM M)`)
   across arbitrary first-order `PAModel`s (`Link123.lean`, `InternalZFToCGB2.lean`,
   `InternalStagesAndHull.lean`, `Link4.lean`), lifting via Gödel–Henkin completeness to
   `paProvable_halts_zf173_iff_zfInconsistent` and `paProvable_halts_zf173_iff_zf380`.
8. **Internalized `zf_157` Verification ([`PA/Zf157.lean`](./PA/Zf157.lean) & [`PA/Zf157/`](./PA/Zf157/), Alex Gu, with an internal agent harness using GPT-6.3-Astra and Claude Fable 5.2)**:
   Inside an arbitrary `PAModel`, checks the `zf_157` bootstrap and its 2,273 instruction windows on
   the `ZfThirdParty` VM (`ArithPhys.lean`), shows that the register program halts iff the falsum of
   its proof calculus belongs to every definable set closed under the rules of the calculus
   (`Sound.lean`, `Compile.lean`, `Complete.lean`), and compares that calculus with `C_NEQ + G_B2`:
   its rules preserve provability in `C_NEQ + G_B2` under a translation of codes (`Tau.lean`,
   `OldCalc.lean`, `RawSound.lean`), and every theorem of `C_NEQ + G_B2` translates to a theorem of
   the machine under the mark of a world of its canonical frame (`Worlds.lean`, `Frame.lean`,
   `Hull.lean`, `Embed.lean`). With `Zf173.Link4` this gives `mHalts M zf157 ↔ MZFInconsistent M`,
   and by Gödel–Henkin completeness `paProvable_halts_zf157_iff_zfInconsistent` and
   `paProvable_halts_zf157_iff_zf173`. The standard model gives
   `Zf157.Semantics.halts_candidate_iff_zfInconsistent` and `Zf157.candidate_equivalent`
   ([`Zf157.lean`](../Zf157.lean)).

---

## 7. Stérin and Woods's 15-State Erdős Machine ([`ErdosTernary15.lean`](./ErdosTernary15.lean))

In [`Cryptids/ErdosTernary15.lean`](../ErdosTernary15.lean) and [`Cryptids/Semantics/ErdosTernary15.lean`](./ErdosTernary15.lean),
we formalize Tristan Stérin and Damien Woods's 15-state binary Turing machine (`erdos_ternary_15`,
[`arXiv:2107.12475`](https://arxiv.org/abs/2107.12475), 2021) for Erdős's conjecture that `2 ^ n`
has a digit `2` in base `3` for every `n > 8`:

```lean
theorem halts_erdosTernary15_iff_exists_counterexample :
    Halts erdosTernary15 ↔ ∃ n : ℕ, 8 < n ∧ 2 ∉ Nat.digits 3 (2 ^ n)

theorem halts_erdosTernary15_iff_not_erdosTernary :
    Halts erdosTernary15 ↔ ¬ ErdosTernaryConjecture
```

1. **Machine (`ErdosTernary15.lean`)**: Proves the tape layout of every stage (counter cell pair, `#`,
   base-3 digits of `2 ^ n` as cell pairs), one lemma per routine (doubling pass, scan for a `2`,
   rewind, counter increment, halt), and `Halts erdosTernary15 ↔ ∃ n, 8 < n ∧ 2 ∉ pw n` with `propext`
   and `Quot.sound` only, where `pw n` is the digit list of `2 ^ n` computed by repeated doubling.
2. **Digits (`Semantics/ErdosTernary15.lean`)**: Proves `pw n = Nat.digits 3 (2 ^ n)` and derives both
   theorems above (`Classical.choice` enters through `Nat.digits`, and the negated form also uses
   Markov's Principle via `not_forall`, as for `¬ GoldbachConjecture`).

---

## 8. Stérin's 14-State Erdős Machine ([`ErdosTernary14.lean`](./ErdosTernary14.lean))

In [`Cryptids/ErdosTernary14.lean`](../ErdosTernary14.lean) and [`Cryptids/Semantics/ErdosTernary14.lean`](./ErdosTernary14.lean),
we formalize Tristan Stérin's 14-state binary Turing machine for the same conjecture (`erdos_ternary_14`,
[announced](https://discord.com/channels/960643023006490684/1561295445312151622/1562203343114473472) on the bbchallenge Discord in October 2026 and listed on the
[Cryptids](https://wiki.bbchallenge.org/w/index.php?title=Cryptids&oldid=9722) page of the bbchallenge wiki):

```lean
theorem candidate_fewer_states : candidate.states < reference.states

theorem candidate_equivalent : Halts candidate ↔ Halts reference

theorem halts_candidate_iff_not_erdosTernary :
    Halts candidate ↔ ¬ ErdosTernaryConjecture
```

with `candidate = erdosTernary14` and `reference = erdosTernary15`.

1. **Machine (`ErdosTernary14.lean`)**: The machine keeps `2 ^ n` in unary and reads its base-3 digits
   by repeated division by `3`, with a single `0` in the block marking where the quotient ends.
   One lemma per routine (division round and its three outcomes, return to the start, counter
   increment, halt, doubling) gives `Halts erdosTernary14 ↔ ∃ n, 8 < n ∧ 2 ∉ pw n` with `propext` and
   `Quot.sound` only, using `Has2 (2 ^ n) ↔ 2 ∈ pw n` to connect the divisions with `pw`.
   `candidate_equivalent` follows from the same statement for `erdosTernary15`, so it is also
   constructive.
2. **Semantics (`Semantics/ErdosTernary14.lean`)**: Composes `candidate_equivalent` with
   `halts_erdosTernary15_iff_not_erdosTernary` (`Classical.choice` through `Nat.digits`, and
   Markov's Principle via `not_forall`, as in Section 7).

## 9. Brocard machines with 27, 26, 23, and 22 states

In [`Cryptids/Brocard27.lean`](../Brocard27.lean) and [`Cryptids/Semantics/Brocard27.lean`](./Brocard27.lean),
we formalize a new 27-state binary Turing machine for Brocard's problem (`brocard_27`, Daniel Veljjanoski with
Claude (Anthropic) as assistant, November 2026), and in [`Cryptids/Brocard26.lean`](../Brocard26.lean)
and [`Cryptids/Semantics/Brocard26.lean`](./Brocard26.lean) we formalize its 26-state compression
(`brocard_26`, `27 → 26` states, Raidh Shaaz Waleed, 2026):

```lean
theorem halts_brocard27_iff_exists_tri :
    ConjectureMachines.Halts brocard27 ↔ ∃ n, 8 ≤ n ∧ IsTri (V n)

theorem halts_brocard27_iff_exists_square :
    ConjectureMachines.Halts brocard27 ↔ ∃ n, 7 < n ∧ IsSquare (n.factorial + 1)

theorem halts_brocard27_iff_not_brocard :
    ConjectureMachines.Halts brocard27 ↔ ¬ BrocardConjecture
```

with `V n = n.factorial / 8` and `IsTri x ↔ ∃ k, x = 1 + 2 + ⋯ + k`.

1. **Machine (`Brocard27.lean`)**: The tape holds `n` cells and `n! / 8` cells in unary. A round
   multiplies the second block by `n + 1` (a hole walks through the first block, one copy per
   cell, and at the start of each round `LN0`/`LN1` write one cell left of the first block), then
   tests the result by subtracting `1, 2, 3, …` with a chunk block whose hole walks left; the
   blank beyond the chunk block acts as its hole, so each wrap grows it for free. A success
   counts the ones of the second block modulo `4` on the way back: residue `0` halts, which by
   `32 ∣ n!` is exactly the case `n ≥ 8`; the known solutions give `3 ≡ 3`, `15 ≡ 3` and
   `630 ≡ 2 (mod 4)` and return to the next round. There is no start state: the machine starts
   in the state that begins a test, which on the blank tape writes one cell and enters the
   loop; `45` steps later the loop is at the test of round `4`.
   One lemma per routine (copy step and loop, counter step and loop, merge, unit, chunk loop by
   strong induction, fail, wrap, success, gate, start) gives `halts_brocard27_iff_exists_tri` with
   `propext` and `Quot.sound` only.
2. **Semantics (`Semantics/Brocard27.lean`)**: `n! + 1 = m ^ 2` with `n ≥ 4` forces `m = 2k + 1`
   and `n! / 8 = k (k + 1) / 2`, so `IsSquare (n! + 1) ↔ IsTri (n! / 8)` (`isSquare_iff_isTri`,
   constructive), which gives `halts_brocard27_iff_exists_square` without `Classical.choice`;
   `halts_brocard27_iff_not_brocard` uses Markov's Principle via `by_contra` (as with `not_forall`
   in Section 7).
3. **26-State Reduction (`Brocard26.lean`, `Semantics/Brocard26.lean`)**: Eliminates merge state
   `X` (`27 → 26` states) by routing `EN(0)` to `M1` (`0R22`), bouncing `M1(1) → M2(0) → Bs` across
   the template `B`, and letting `Bs(0) = 1L10` (`TLs`) serve both multiplication merge and
   suppressed-success recovery (`(a + 1) % 4 ∈ {2, 3}`). Constructive induction on `a + 2 - S`
   (`retest_loop`, `chunk_loop_from`) proves that every suppressed re-test strictly increases chunk
   size `S` and terminates in `roundCfg n a`, while `start` verifies the 70-step zero-extra-state
   blank-tape bootstrap (`TLx(0) = 1L2`, `M1(0) = 1L3`, `51/51` active cells visited by step
   `1,460`). This gives zero-axiom `Brocard26.candidate_fewer_states` (`[]`), constructive
   `Brocard26.candidate_equivalent` and `Brocard26.Semantics.halts_candidate_iff_exists_square`
   (`["propext", "Quot.sound"]`), and `Brocard26.Semantics.halts_candidate_iff_not_brocard`.

4. **23-state reduction (`Brocard23.lean`, `Semantics/Brocard23.lean`)**: `brocard_23`
   (Alex Gu, December 2026, obtained with an internal agent harness using Claude Opus 5.5;
   [`artifacts/brocard_23/`](../../artifacts/brocard_23/README.md)) is a `23`-state machine with
   `Brocard23.candidate_fewer_states` (`23 < 27`, zero axioms) and the constructive equivalence
   `Brocard23.candidate_equivalent : Halts candidate ↔ Halts brocard27`. The triangularity test is
   merged into the multiplication: every cell appended to the copy block pushes a counter
   `S = 1^u 0 1^v` one cell to the right, so `u = 0` exactly when the block length is triangular,
   and the mod-`4` gate is merged into the walk across the template at the end of each round.
   Composing with the `brocard_27` theorems above gives

   ```lean
   theorem Brocard23.Semantics.halts_candidate_iff_exists_square :
       Halts Brocard23.candidate ↔ ∃ n, 7 < n ∧ IsSquare (n.factorial + 1)

   theorem Brocard23.Semantics.halts_candidate_iff_not_brocard :
       Halts Brocard23.candidate ↔ ¬ BrocardConjecture
   ```

   the first constructively (`propext`, `Quot.sound`) and the second with Markov's Principle.

5. **22-state reduction.** The copy-pass restart and counter extension share two sweep states.
   At the second boundary the machine writes a temporary one. The next cell is blank at the
   counter end and contains a one at the start of the nonempty copy block. This determines whether
   to keep the new counter cell or restore the separator. The blank tape reaches the first complete
   round in 56 steps. [Machine proof](../Brocard22.lean), [semantics](./Brocard22.lean).

   ```lean
   theorem Brocard22.Semantics.halts_candidate_iff_exists_square :
       Halts Brocard22.candidate ↔ ∃ n : ℕ, 7 < n ∧ IsSquare (n.factorial + 1)
   ```

   `Brocard22.candidate_fewer_states` proves `22 < 23` with zero axioms. The square theorem and
   `Brocard22.candidate_equivalent` use only `propext` and `Quot.sound`. The negated-conjecture
   theorem also uses `Classical.choice`.

---

## 10. Weak Collatz Machines ([`WeakCollatz75.lean`](./WeakCollatz75.lean), [`WeakCollatz41.lean`](./WeakCollatz41.lean), [`WeakCollatz27.lean`](./WeakCollatz27.lean), [`WeakCollatz17.lean`](./WeakCollatz17.lean), [`WeakCollatz16.lean`](./WeakCollatz16.lean), and [`WeakCollatz15.lean`](./WeakCollatz15.lean))

In [`Cryptids/WeakCollatz75.lean`](../WeakCollatz75.lean), [`Cryptids/WeakCollatz41.lean`](../WeakCollatz41.lean),
[`Cryptids/WeakCollatz27.lean`](../WeakCollatz27.lean), [`Cryptids/WeakCollatz17.lean`](../WeakCollatz17.lean),
[`Cryptids/WeakCollatz16.lean`](../WeakCollatz16.lean), [`Cryptids/WeakCollatz15.lean`](../WeakCollatz15.lean),
and their semantics modules [`WeakCollatz75.lean`](./WeakCollatz75.lean),
[`WeakCollatz41.lean`](./WeakCollatz41.lean), [`WeakCollatz27.lean`](./WeakCollatz27.lean),
[`WeakCollatz17.lean`](./WeakCollatz17.lean), [`WeakCollatz16.lean`](./WeakCollatz16.lean),
and [`WeakCollatz15.lean`](./WeakCollatz15.lean),
we formalize a 75-state reference machine (`weak_collatz_75`,
improving on the unverified 124-state `bbchallenge` wiki machine) and five successive state reductions
(`weak_collatz_41`, `weak_collatz_27`, `weak_collatz_17`, `weak_collatz_16`, and `weak_collatz_15`,
`75 → 41 → 27 → 17 → 16 → 15` states) for Tao's Weak Collatz Conjecture
(absence of nontrivial positive cycles of `terras n = n / 2` if `n` is even, `(3 * n + 1) / 2` if `n`
is odd, outside `{1, 2}`):

```lean
theorem halts_weakCollatz75_iff_exists_cycle :
    ConjectureMachines.Halts weakCollatz75 ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2

theorem halts_weakCollatz75_iff_bohmSontacchi :
    ConjectureMachines.Halts weakCollatz75 ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x)

theorem halts_weakCollatz75_iff_not_weakCollatz :
    ConjectureMachines.Halts weakCollatz75 ↔ ¬ WeakCollatzConjecture
```

together with `candidate_fewer_states` (`[]` zero axioms), `candidate_equivalent`,
`Semantics.halts_candidate_iff_exists_cycle`, `Semantics.halts_candidate_iff_bohmSontacchi`
(`["propext", "Quot.sound"]`, zero `Classical.choice`), and
`Semantics.halts_candidate_iff_not_weakCollatz` for `WeakCollatz41` (`41 < 75`), `WeakCollatz27`
(`27 < 41`), `WeakCollatz17` (`17 < 27`), `WeakCollatz16` (`16 < 17`), and `WeakCollatz15`
(`15 < 16`).

1. **Machines & Constructive Cycle-Maximum Pigeonhole (`WeakCollatz75.lean`, `WeakCollatz41.lean`, `WeakCollatz27.lean`, `WeakCollatz17.lean`, `WeakCollatz16.lean`, `WeakCollatz15.lean`)**:
   Every nontrivial cycle `C` outside `{1, 2}` attains a maximum `M = max C ≥ 3` whose orbit stays
   inside `[3, M]` and repeats in `1 ≤ j ≤ M - 2` steps (`exists_bounded_cycle_max`, proved via
   constructive finite pigeonhole `nat_pigeonhole_constructive` with `propext` and `Quot.sound` only).
   `weak_collatz_75` and `weak_collatz_41` test `1 ≤ j ≤ x` per stage `x ≥ 3` (with `weak_collatz_41`
   eliminating unbounded blank gaps via single-zero markers, in-place `terras` hole-shifting, local
   `2p` comparison/restoration, and 1-pass triple-building); `weak_collatz_27` drops the step-counter
   block `1^c` altogether via zero-counter cycle-maximum dovetailing (`y = 1` and `terras y > x`
   stage aborts); `weak_collatz_17` replaces `1^x 0 1^y` with the single-separator popcount
   conservation law `d + y = x` (`0^∞ 1^d [0] 1^y 0^∞`), eliminating comparison, restoration, and
   stage-doubling passes (`33/33` active cells visited); `weak_collatz_16` proves constructively
   that every nontrivial cycle maximum is even (`even_of_stageHalts`), testing only even stages
   `x = 2, 4, 6, ...` (`x ↦ x + 2`) to eliminate the abort-trim state (`31/31` active cells visited);
   and `weak_collatz_15` replaces inward parity-squeezing with a Parity-Back + Left-to-Right
   Pair-Eater architecture under the shifted conservation law `d + n = x - 1` (`n = y - 1`,
   zero-state `y = 2` abort, 1-step odd decrement, 6-step boot, `29/29` active cells visited by
   step `93`).
2. **Semantics (`Semantics/WeakCollatz75.lean`, `Semantics/WeakCollatz41.lean`, `Semantics/WeakCollatz27.lean`, `Semantics/WeakCollatz17.lean`, `Semantics/WeakCollatz16.lean`, `Semantics/WeakCollatz15.lean`)**:
   Proves the algebraic telescope `2 ^ n * terras^[n] x = 3 ^ v.sum * x + collatzCycleNum v` along
   `v = terrasParityWord n x` to obtain the Böhm–Sontacchi (1978) Diophantine cycle equation and
   nontrivial-cycle equivalence without `Classical.choice`, and derives equivalence with
   `¬ WeakCollatzConjecture` via Markov's Principle (`not_forall`), transported along
   `WeakCollatz41.candidate_equivalent`, `WeakCollatz27.candidate_equivalent`,
   `WeakCollatz17.candidate_equivalent`, `WeakCollatz16.candidate_equivalent`, and
   `WeakCollatz15.candidate_equivalent`.

---

## 11. A 21-State Legendre Machine ([`Legendre21.lean`](./Legendre21.lean))

In [`Cryptids/Legendre21.lean`](../Legendre21.lean) and [`Cryptids/Semantics/Legendre21.lean`](./Legendre21.lean),
we formalize a new 21-state binary Turing machine for Legendre's conjecture (`legendre_21`, Daniel Veljjanoski with
Claude (Anthropic) as assistant, November 2026):

```lean
theorem halts_legendre21_iff :
    ConjectureMachines.Halts legendre21 ↔ ∃ n, 1 ≤ n ∧ EmptyInterval n

theorem halts_legendre21_iff_exists_gap :
    ConjectureMachines.Halts legendre21 ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2)

theorem halts_legendre21_iff_not_legendre :
    ConjectureMachines.Halts legendre21 ↔ ¬ LegendreConjecture
```

with `EmptyInterval n ↔ ∀ x, n * n < x → x < (n + 1) * (n + 1) → ¬ IsPrime x` and `IsPrime` the
predicate of `Cryptids/Goldbach21.lean`.

1. **Machine (`Legendre21.lean`)**: The tape holds the number under test in unary, a separator, a
   flag cell and a walker area. The primality test is the one of `goldbach_21`; sixteen of the 21
   states are its states. The machine is embedded into the 25-state numbering of
   `Goldbach21.edited` (`leg25`), so the step and scan lemmas and the machine-generic pass lemmas
   of `Goldbach21.lean` apply unchanged, and the lemmas stated there for `edited` only are proved
   again, for every machine with the cells of the test (`TestCells`); `test_eval` says that from
   a test event the machine reaches the exit that decides `IsPrime t` with the block restored.
   After each test the hole of the walker area moves one cell
   left. Interval `n` (`n ^ 2, …, n ^ 2 + 2 n`) starts with `2 n` ones in the walker area; its
   first prime sets the flag and is tested twice; the hole reaches the left end at the last
   number, with the flag set (`cycle_adv`: the next interval starts with `2 n + 2` ones) or clear
   (`cycle_halt`: the machine halts). The first `17` steps are run concretely, and interval `1`
   follows from the general lemmas. This gives `halts_legendre21_iff` with `propext` and
   `Quot.sound` only.
2. **Semantics (`Semantics/Legendre21.lean`)**: `isPrime_iff_prime` (`Semantics/Goldbach.lean`) and
   `Nat.pow_two`
   give `halts_legendre21_iff_exists_gap` without `Classical.choice`;
   `halts_legendre21_iff_not_legendre` uses Markov's Principle via `by_contra` (as in Section 9).

---

## 12. Kurepa Machines ([`Kurepa19.lean`](./Kurepa19.lean) and [`Kurepa18.lean`](./Kurepa18.lean))

In [`Cryptids/Kurepa19.lean`](../Kurepa19.lean) and [`Cryptids/Semantics/Kurepa19.lean`](./Kurepa19.lean),
we formalize a new 19-state binary Turing machine for Kurepa's left factorial conjecture (`kurepa_19`, Daniel
Veljjanoski with Claude (Anthropic) as assistant, November 2026):

```lean
theorem halts_kurepa19_iff :
    ConjectureMachines.Halts kurepa19 ↔ ∃ S, 2 ≤ S ∧ 2 * S ∣ leftFact S

theorem halts_kurepa19_iff_exists_dvd :
    ConjectureMachines.Halts kurepa19 ↔ ∃ n : ℕ, 2 < n ∧ n ∣ leftFactorial n

theorem halts_kurepa19_iff_not_kurepa :
    ConjectureMachines.Halts kurepa19 ↔ ¬ KurepaConjecture
```

with `leftFactorial n = 0! + 1! + ⋯ + (n - 1)!` (`Cryptids/Propositions.lean`; `leftFact` is the same
function in `Cryptids/Kurepa19.lean`).

1. **Machine (`Kurepa19.lean`)**: At the start of round `S` the tape holds `N` (`S` ones), `A`
   (`!S / 2 + S - 1` ones) and `T` (`S! / 2` ones). `multiply` follows the `S + 1` copy passes
   (`copy_loop`, `en_loop`); `test_loop` follows the test, in which the hole of `N` moves one cell,
   cyclically through `S` cells, for every cell of `A`; `round_halt` and `round_next` say that the round halts
   exactly if `S ∣ |A| + 1`, and otherwise ends at the start of round `S + 1`, for every position of
   the head in `N`. `dvd_av_iff` turns the condition into `2 S ∣ !S`. The first `15` steps are run
   concretely. This gives `halts_kurepa19_iff` with `propext` and `Quot.sound` only.
2. **Semantics (`Semantics/Kurepa19.lean`)**: `exists_two_mul_dvd_iff` shows that `2 S ∣ !S` for some
   `S ≥ 2` if and only if `n ∣ !n` for some `n > 2` (an odd `n` passes the test itself; an even
   `n = 2 j` has `j > 2` and `j ∣ !j`, by `dvd_leftFact_iff`, and the step is repeated until the
   number is odd), which gives
   `halts_kurepa19_iff_exists_dvd` without `Classical.choice`; `halts_kurepa19_iff_not_kurepa` uses
   Markov's Principle via `by_contra` (as in Section 9). `halts_kurepa19_iff_exists_prime` is the form
   with odd primes, and `leftFactorial_eq_sum` relates `leftFactorial` to Mathlib's `Finset.sum`.
3. **18-state reduction (`Kurepa18.lean`, `Semantics/Kurepa18.lean`)**: `kurepa_18`
   (Alex Gu, December 2026, obtained with an internal agent harness using Claude Opus 5.5;
   [`artifacts/kurepa_18/`](../../artifacts/kurepa_18/README.md)) is an `18`-state machine with
   `Kurepa18.candidate_fewer_states` (`18 < 19`, zero axioms) and the constructive equivalence
   `Kurepa18.candidate_equivalent : Halts candidate ↔ Halts kurepa19`. It keeps the tape layout and
   the rounds of `kurepa_19`; the end of the multiplication and the wrap of the test share one walk
   back to the start of `N` (`EN` reading the separator goes to `R1`, and one state `X` skips the
   blank and the first cell of `N`), and the state `G` that `X` hands over to reads `1` there and
   acts as `EN`. `halts_kurepa18_iff` (`Halts kurepa18 ↔ ∃ S, 2 ≤ S ∧ 2 * S ∣ leftFact S`) follows
   the proof of `halts_kurepa19_iff` (the head that opens the hole of `N` is `EN` or `G`, `sOpen`;
   the first `35` steps are run concretely), and composing with the `kurepa_19` theorems above gives

   ```lean
   theorem Kurepa18.Semantics.halts_candidate_iff_exists_dvd :
       Halts Kurepa18.candidate ↔ ∃ n : ℕ, 2 < n ∧ n ∣ leftFactorial n

   theorem Kurepa18.Semantics.halts_candidate_iff_not_kurepa :
       Halts Kurepa18.candidate ↔ ¬ KurepaConjecture
   ```

   the first constructively (`propext`, `Quot.sound`) and the second with Markov's Principle.

---

## 13. A 22-State Oppermann Machine ([`Oppermann22.lean`](./Oppermann22.lean))

In [`Cryptids/Oppermann22.lean`](../Oppermann22.lean) and [`Cryptids/Semantics/Oppermann22.lean`](./Oppermann22.lean),
we formalize a new 22-state binary Turing machine for Oppermann's conjecture (`oppermann_22`, Daniel Veljjanoski with
Claude (Anthropic) as assistant, November 2026):

```lean
theorem halts_oppermann22_iff :
    ConjectureMachines.Halts oppermann22 ↔ ∃ n, 2 ≤ n ∧ (EmptyLeft n ∨ EmptyRight n)

theorem halts_oppermann22_iff_exists_gap :
    ConjectureMachines.Halts oppermann22 ↔
      ∃ n : ℕ, 2 ≤ n ∧
        ((∀ p : ℕ, p.Prime → ¬ (n ^ 2 - n < p ∧ p < n ^ 2)) ∨
         (∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < n ^ 2 + n)))

theorem halts_oppermann22_iff_not_oppermann :
    ConjectureMachines.Halts oppermann22 ↔ ¬ OppermannConjecture
```

with `EmptyLeft n ↔ ∀ x, n * n - n < x → x < n * n → ¬ IsPrime x`,
`EmptyRight n ↔ ∀ x, n * n < x → x < n * n + n → ¬ IsPrime x`, and `IsPrime` the predicate of
`Cryptids/Goldbach21.lean`.

1. **Machine (`Oppermann22.lean`)**: The tape holds the number under test in unary, a separator, a
   flag cell and a walker area. The primality test is the one of `goldbach_21`; sixteen of the 22
   states are its states. The machine is embedded into the 25-state numbering of
   `Goldbach21.edited` (`opp25`), so the step and scan lemmas and the machine-generic pass lemmas
   of `Goldbach21.lean` apply unchanged, and `opp25` has the cells of the test of `legendre_21`
   (`testCells_opp25`), so the test lemmas of `Legendre21.lean` apply too; `test_eval` says that
   from a test event the machine reaches the exit that decides `IsPrime t` with the block
   restored. After each test the hole of the walker area moves two
   cells left. Block `j` (`qs j, …, qs (j + 1) - 1` with `qs j = ⌊j² / 4⌋`) starts with `j - 1`
   ones in the walker area; a prime sets the flag; at the last number the hole would land on the
   flag cell or pass it, with the flag set (`block_adv`: the next block starts with `j` ones) or
   clear (`block_halt`: the machine halts, for even `j` one number later, where
   `not_isPrime_qs` says that a quarter-square is not prime). The first `9` steps are run
   concretely, and the tests of `0, …, 11` follow from the general lemmas and bring the machine
   to the start of block `7` (`boot_block`); `small_cases` covers `n = 2, 3`. This gives
   `halts_oppermann22_iff` with `propext` and `Quot.sound` only.
2. **Semantics (`Semantics/Oppermann22.lean`)**: `isPrime_iff_prime` (`Semantics/Goldbach.lean`) and
   `Nat.pow_two`
   give `halts_oppermann22_iff_exists_gap` without `Classical.choice`;
   `halts_oppermann22_iff_not_oppermann` uses Markov's Principle via `by_contra` (as in Section 9).

---

## 14. A 25-State Lemoine Machine ([`Lemoine25.lean`](../Lemoine25.lean))

In [`Cryptids/Lemoine25.lean`](../Lemoine25.lean) and [`Cryptids/Semantics/Lemoine25.lean`](./Lemoine25.lean),
we formalize a 25-state binary Turing machine for Lemoine's conjecture (`lemoine_25`):

```lean
theorem halts_lemoine25_iff :
    ConjectureMachines.Halts lemoine25 ↔
      ∃ w : ℕ, ¬ ∃ p q : ℕ, IsPrime p ∧ IsPrime q ∧ 2 * w + 7 = p + 2 * q

theorem halts_lemoine25_iff_exists_counterexample :
    ConjectureMachines.Halts lemoine25 ↔
      ∃ n : ℕ, 7 ≤ n ∧ Odd n ∧ ∀ p q : ℕ, p.Prime → q.Prime → n ≠ p + 2 * q

theorem halts_lemoine25_iff_not_lemoine :
    ConjectureMachines.Halts lemoine25 ↔ ¬ LemoineConjecture
```

1. **Machine (`Lemoine25.lean`)**: Under state permutation `0 <-> 7` (`raw25`), states `0..13` preserve the 14-state single-zero-safe primality kernel of `goldbach_19`, operating on `0 1^(p+1) 0 1^(q+1) 0` for odd `n = p + 2q >= 7` with `q >= 2` and odd `p >= 1`. From `pairCfg p q` (`q14` on `1`): if `p = 1`, the kernel halts in 2 steps at `(2, 0)` (`entry_p1_halts`); if `p` is composite (`compExitCfg`) or `p` is prime and `q` is composite, states `15..19` step `(p, q)` to `(p - 2, q + 1)` (`cmp_finish` and `cmp_p_entry`), preserving `p + 2q = n`; if both `p` and `q` are prime, states `20..24` rewrite the tape and the run finishes through the kernel and the composite-step entry (`cmp_p_entry`) at `pairCfg (p + 2q - 2) 2`, advancing `n` to `n + 2` (`pair_both_prime`). Starting from the blank tape in state `0` (kernel state `7`), `boot_74` reaches `pairCfg 3 2` (`n = 7`) in 74 steps. `halts_lemoine25_iff` uses `propext` and `Quot.sound` only.
2. **Semantics (`Semantics/Lemoine25.lean`)**: `isPrime_iff_prime` (`Semantics/Goldbach.lean`) establishes `halts_lemoine25_iff_exists_counterexample` constructively (`propext` and `Quot.sound` only), and `halts_lemoine25_iff_not_lemoine` uses Markov's Principle via `by_contra`.

---

## 15. A 24-State Lemoine Machine ([`Lemoine24.lean`](../Lemoine24.lean))

In [`Cryptids/Lemoine24.lean`](../Lemoine24.lean) and [`Cryptids/Semantics/Lemoine24.lean`](./Lemoine24.lean),
we formalize a 24-state binary Turing machine for Lemoine's conjecture (`lemoine_24`, `25 → 24`):

```lean
theorem halts_lemoine24_iff :
    ConjectureMachines.Halts lemoine24 ↔ ∃ w : ℕ, ¬ HasLemoinePair (2 * w + 7)

theorem candidate_equivalent : Halts Lemoine24.candidate ↔ Halts Lemoine24.reference

theorem Semantics.halts_candidate_iff_exists_counterexample :
    Halts Lemoine24.candidate ↔
      ∃ n : ℕ, 7 ≤ n ∧ Odd n ∧ ∀ p q : ℕ, p.Prime → q.Prime → n ≠ p + 2 * q

theorem Semantics.halts_candidate_iff_not_lemoine :
    Halts Lemoine24.candidate ↔ ¬ LemoineConjecture
```

1. **Machine (`Lemoine24.lean`)**: Under state permutation `0 <-> 10` (`raw24`), states `0..20` follow the numbering of `goldbach_21`; state `21` enters the left block, `22` is the extra divisor step and `23` the start helper. A pair `(a, b)` with `a + b = n` is `0 1^(a+1) 0 1^(b+1) 0` (`pairCfg a b`). The counter-tape kernel of `goldbach_21` with divisor step `2` runs from `cfg6 k r` (divisor `k + 2`, block value `k + 3 + r`) to the passing exit exactly when `KP k r` holds (`cfg6_eval`); the left test (divisors `3, 5, …`) passes exactly on odd primes (`KP_one_iff`, `left_eval`) and the right test (divisors `4, 6, …`) exactly on twice a prime (`KP_two_iff`, `right_eval`). A failed pair moves to `(a - 1, b + 1)` (`left_fail`, `right_fail`), a passing pair to `(a + b + 1, 1)` (`right_pass`), and `a = 0` halts in state `21` reading `0` (`pair_zero_halts`); since mirrored pairs are both scanned, a stage passes exactly when `n = p + 2q` (`search`). Starting from the blank tape in state `0` (`raw24` state `10`), `boot_110` reaches `pairCfg 6 1` (`n = 7`) in 110 steps. `halts_lemoine24_iff` and `candidate_equivalent` use `propext` and `Quot.sound` only; `candidate_fewer_states` (`24 < 25`) uses no axioms.
2. **Semantics (`Semantics/Lemoine24.lean`)**: composing `candidate_equivalent` with `Semantics/Lemoine25.lean` gives `halts_candidate_iff_exists_counterexample` constructively (`propext` and `Quot.sound` only) and `halts_candidate_iff_not_lemoine` with Markov's Principle.

---

## 16. A 12-State Primality Core: 20-State Legendre and 21-State Oppermann Machines ([`Legendre20.lean`](./Legendre20.lean), [`Oppermann21.lean`](./Oppermann21.lean))

In [`Cryptids/Core12.lean`](../Core12.lean), [`Cryptids/Legendre20.lean`](../Legendre20.lean),
[`Cryptids/Oppermann21.lean`](../Oppermann21.lean) and their semantics files, we formalize a
12-state unary primality core and two machines built around it (`legendre_20` and `oppermann_21`,
Daniel Veljjanoski with Claude (Anthropic) as assistant, December 2026). The core is a variant of
the 14-state primality kernel of `goldbach_19` by Teruhashisama
([`Goldbach19.lean`](../Goldbach19.lean)): twenty of its 21 cells are cells of that kernel, and the
one new cell, `K : 1 → 1 R D`, makes the divisors run downward.

```lean
theorem halts_legendre20_iff_exists_gap :
    ConjectureMachines.Halts legendre20 ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2)

theorem halts_legendre20_iff_not_legendre :
    ConjectureMachines.Halts legendre20 ↔ ¬ LegendreConjecture

theorem halts_oppermann21_iff_exists_gap :
    ConjectureMachines.Halts oppermann21 ↔
      ∃ n : ℕ, 2 ≤ n ∧
        ((∀ p : ℕ, p.Prime → ¬ (n ^ 2 - n < p ∧ p < n ^ 2)) ∨
         (∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < n ^ 2 + n)))

theorem halts_oppermann21_iff_not_oppermann :
    ConjectureMachines.Halts oppermann21 ↔ ¬ OppermannConjecture
```

1. **Core (`Core12.lean`)**: `Core M` lists the twelve states and the 21 cells of the core inside
   a machine `M` with any number of states; a machine gives its `Core` by `rfl` for each cell. For
   a block of `b + 2` ones entered by `D` on its last `1`, `Core.test_prime` says that if `b + 2`
   is prime, `K` reads a `0` on the cell left of the block with the block unchanged, and
   `Core.test_composite` that otherwise `K` reads a `0` inside the block; the divisors
   `b + 1, b, …` are tried by repeated subtraction. Both use `propext` and `Quot.sound` only. The
   file also has `decPrime`, a scoped instance that decides `Nat.Prime` by trial division
   (`Nat.prime_def_lt`) without `Classical.choice`.
2. **Machines (`Legendre20.lean`, `Oppermann21.lean`)**: the interval logic of `legendre_21` and
   the block logic of `oppermann_22` (Sections 11 and 13), with the walker coming back to the
   right end of the number, where the test is entered; after the single exit of the test (`K`
   reading `0`), `V` tells a prime from a composite. `start_ev` runs the first `103` (Legendre)
   and `31` (Oppermann) steps concretely, to the test of `4` and of `2`. The event lemmas use
   `Core.test_prime` and `Core.test_composite`; the interval and block parts are ports of the
   proofs of `legendre_21` and `oppermann_22`. This gives `halts_iff_no_prime` in both files and
   `halts_oppermann21_iff` with `propext` and `Quot.sound` only.
3. **Semantics (`Semantics/Legendre20.lean`, `Semantics/Oppermann21.lean`)**: the machine files
   state primality with Mathlib's `Nat.Prime`, decided by `decPrime`, and `Nat.pow_two` gives the
   two gap equivalences without `Classical.choice`; the `¬ LegendreConjecture` and
   `¬ OppermannConjecture` equivalences use Markov's Principle via `by_contra` (as in Section 9).

---

## 17. An 18-State Catalan–Mersenne Machine ([`CatalanMersenne18.lean`](./CatalanMersenne18.lean))

In [`Cryptids/CatalanMersenne18.lean`](../CatalanMersenne18.lean) and [`Cryptids/Semantics/CatalanMersenne18.lean`](./CatalanMersenne18.lean),
we formalize a new 18-state binary Turing machine for the Catalan–Mersenne conjecture (`catalan_mersenne_18`):

```lean
theorem halts_catalanMersenne18_iff :
    ConjectureMachines.Halts catalanMersenne18 ↔ ∃ n : ℕ, ¬ IsPrime (catalanMersenne n)

theorem halts_catalanMersenne18_iff_exists_composite :
    ConjectureMachines.Halts catalanMersenne18 ↔ ∃ n : ℕ, ¬ (catalanMersenne n).Prime

theorem halts_catalanMersenne18_iff_not_catalanMersenne :
    ConjectureMachines.Halts catalanMersenne18 ↔ ¬ CatalanMersenneConjecture
```

with `catalanMersenne 0 = 2`, `catalanMersenne (n + 1) = 2 ^ catalanMersenne n - 1` (`Cryptids/Propositions.lean`),
and `IsPrime` the predicate of `Cryptids/Goldbach21.lean`.

1. **Machine (`CatalanMersenne18.lean`)**: Started in state `0` on the blank tape, a 3-step zero-state
   self-boot writes `11` and enters `entryCfg 2 B0 B0 = stageCfg 0` (`boot_3`). States `5..17` form a
   13-state single-zero-safe trial-division primality kernel (saving one state over `goldbach_19`'s
   14-state kernel by leaving the internal zero unfilled on `5(0) → 0L14` and folding the two-step
   advance into `7(0) → 1R7, 7(1) → 1R8`): for any `p ≥ 2` flanked by zeros, `kernel_prime` reaches
   `primeExitCfg p L R` when `IsPrime p` and `kernel_composite` halts at the unique undefined transition
   `(14, 0)` when `¬ IsPrime p`. States `0..4` form a 5-state `p ↦ 2 ^ p - 1` outer engine iterating
   `y ↦ 2 * y + 1` for `p` rounds (`1^k 0 1^y ↦ 1^(k - 1) 0 1^(2 * y + 1)`) before `2(0) → 0R14`
   re-enters the primality kernel on `c (n + 1) = 2 ^ (c n) - 1` (`primeExit_to_next`). Together with
   `catalanMersenne_ge_two`, this yields `halts_catalanMersenne18_iff` using only `propext` and `Quot.sound`.
2. **Semantics (`Semantics/CatalanMersenne18.lean`)**: `Goldbach21.Semantics.isPrime_iff_prime` gives
   `halts_catalanMersenne18_iff_exists_composite` constructively (zero `Classical.choice`);
   `halts_catalanMersenne18_iff_not_catalanMersenne` follows via Markov's Principle (`by_contra`).
3. **16-State Reduction (`CatalanMersenne16.lean` and `Semantics/CatalanMersenne16.lean`)**: Compresses
   the downward trial-division primality core of `Core12.lean` to 11 states (`states 5..15`,
   eliminating `qD` and `qE` with unique halting transition `(15, 1) = ---`) paired with a 5-state
   mirrored `p ↦ 2 ^ p - 1` outer engine (`states 0..4`, `2`-step blank-tape self-boot). Proves
   `candidate_fewer_states` (`16 < 18`, zero axioms), `halts_catalanMersenne16_iff`,
   `candidate_equivalent : Halts candidate ↔ Halts reference`, and
   `halts_candidate_iff_exists_composite` constructively (`propext`, `Quot.sound`), and
   `halts_candidate_iff_not_catalanMersenne` via Markov's Principle (`Classical.choice`).

---

## 18. Pascal Ochem's 24-State Odd Perfect Number Machine ([`OddPerfect24.lean`](./OddPerfect24.lean))

In [`Cryptids/OddPerfect24.lean`](../OddPerfect24.lean) and [`Cryptids/Semantics/OddPerfect24.lean`](./OddPerfect24.lean),
we formalize the 24-state binary Turing machine for the odd perfect number conjecture found by
GPT 6.2 Astra and published by Pascal Ochem (`odd_perfect_24`, November 2026). The proofs are by
Daniel Veljjanoski with Claude (Anthropic) as assistant; the Lean proof published with the
machine is [`OddPerfect24.lean`](https://www.lirmm.fr/~ochem/opn/OddPerfect24.lean), and Adam R Sophie
has another ([`adamrsophie/OddPerfectNumber`](https://github.com/adamrsophie/OddPerfectNumber)).

```lean
theorem halts_iff_exists_sig :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n, Odd n ∧ sig n n = n

theorem halts_oddPerfect24_iff_exists_divisorSum :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n : ℕ, Odd n ∧ divisorSumBelow n n = n

theorem halts_oddPerfect24_iff_exists_odd_perfect :
    ConjectureMachines.Halts oddPerfect24 ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n

theorem halts_oddPerfect24_iff_not_oddPerfect :
    ConjectureMachines.Halts oddPerfect24 ↔ ¬ OddPerfectConjecture
```

with `divisorSumBelow n m` the sum of the divisors `d < m` of `n`, defined by recursion on `m`
(`Cryptids/Propositions.lean`; `sig` is the same function in `Cryptids/OddPerfect24.lean`).

1. **Machine (`OddPerfect24.lean`)**: At the start of trial `m` of the odd number `N` the tape is
   `1^s 0 1^r 0 1^a 0 0 1^(m - 1)` (`trial`) with `s + r = N`, `a + m = N` and `s = sig N m`.
   `walk_all` follows the walk, in which the hole of the last block moves one cell, cyclically
   through `m` cells, for every cell of `1^a`; `choice_next` and `choice_charge` start trial
   `m + 1` or the charge, as `m ∤ N` or `m ∣ N`; `charge_full` and `charge_part` move `m` units
   from `1^r` to `1^s`, or stop at the first unit that finds `1^r` empty; `fail_halt`, `fail_v`,
   `fail_a` and `restart` say that a failed charge halts exactly if `m = N` and `r = 0`, and
   otherwise leads to the first trial of `N + 2`. `trials` chains the trials of one `N` and
   `number` gives its outcome; the first `125` steps are run concretely (`start`), and `reach`
   iterates over `N = 5, 7, …`. This gives `halts_iff_exists_sig` with `propext` and
   `Quot.sound` only: `sig` is defined by recursion and not as a `Finset` sum, because `Finset`
   intervals of `ℕ`, and with them Mathlib's `Nat.Perfect`, depend on `Classical.choice`
   (through `Nat.instLocallyFiniteOrder`).
2. **Semantics (`Semantics/OddPerfect24.lean`)**: `sig_eq_divisorSumBelow` gives
   `halts_oddPerfect24_iff_exists_divisorSum` without `Classical.choice`; `perfect_iff_sig`
   (`Nat.Perfect N ↔ sig N N = N` for `N > 0`) gives `halts_oddPerfect24_iff_exists_odd_perfect`,
   and `halts_oddPerfect24_iff_not_oddPerfect` uses Markov's Principle via `by_contra` (as in
   Section 9).

---

## 19. 102-State Beal's Conjecture Machine ([`Beal102.lean`](./Beal102.lean))

In [`Cryptids/Beal102.lean`](../Beal102.lean) (with helper modules under [`Cryptids/Beal102/`](../Beal102/)) and
[`Cryptids/Semantics/Beal102.lean`](./Beal102.lean), we formalize `beal_102`, a 102-state binary Turing machine
for Beal's conjecture (`BealConjecture` in `Cryptids/Propositions.lean`, Section 14).

```lean
theorem halts_beal102_iff_exists_counterexample :
    ConjectureMachines.Halts beal102 ↔
      ∃ A B C x y z : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧
        A ^ x + B ^ y = C ^ z ∧ Nat.gcd A (Nat.gcd B C) = 1

theorem halts_beal102_iff_not_beal :
    ConjectureMachines.Halts beal102 ↔ ¬ BealConjecture
```

1. **Arithmetic Reduction (`Beal102/Arith.lean`)**: Instead of enumerating 6-tuples directly (which risks
   diverging on `1 ^ x = 1` or requiring 3-way base GCD), `beal_102` searches value-ordered sums `S = 2, 3, …`
   and splits `S = U + V` (`1 ≤ V < S`) for `isPow3 S ∧ isPow3 V ∧ isPow3 U ∧ Nat.gcd U V = 1`, where
   `isPow3 n` holds iff `n = 1` or `n = b ^ e` with `b ≥ 2, e ≥ 3`. `gcd_pow_eq_one_of_beal` proves
   constructively (without prime factorization or `Classical.choice`) that any coprime counterexample
   `(A, B, C, x, y, z)` yields a scaled counterexample with `Nat.gcd (A ^ x) (B ^ y) = 1`.
2. **Machine & Simulation (`Beal102/Step.lean`, `Subroutines.lean`, `IsPow3.lean`, `Beal102.lean`)**:
   A 2-step blank-tape self-boot enters stage `S = 2`. Polymorphic `IsPow3` uses a conserved-budget
   `s + r = n` unary loop with early stop `b ^ 2 > n`; `CopyPrev` non-destructively duplicates the
   preceding block; and symmetric Euclidean subtraction `GCD` halts at the unique undefined transition
   `(71, 0)` iff `Nat.gcd U V = 1`. This proves `halts_beal102_iff_exists_counterexample` using only
   `propext` and `Quot.sound`.
3. **Semantics (`Semantics/Beal102.lean`)**: `halts_beal102_iff_not_beal` connects the constructive
   existential equivalence to `¬ BealConjecture` via Markov's Principle (`by_contra`).
