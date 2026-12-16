# W2 and its activity twin (15 states, 2 symbols)

[Note](../../../papers/binary/w2.pdf) · maxilism

From a blank tape, W2 and W2_S halt with the same tape. **W2_S takes strictly more steps.** Both leave more ones than `J15_fw13`. Both also exceed the final count of the four-loop `M14_fw3x4` plus one mark.

## Machine tables

Start in A on an all-zero tape. Underscores separate states A through O. Each row gives the read-0 and read-1 instructions in that order. A triple specifies the bit written, move and next state. `Z` halts.

**W2** (`W9_J15_w2`)

```text
1LG1LA_0LI1RC_0LD1LG_0RK1LD_0RH1RL_1RB1RF_1LH0LA_1RF0RN_1LJ1LI_0LK1LI_1RL1RE_0RL0RF_0LG0RN_1LM1RO_1RZ1RM
```

**W2_S** (`W9_J15_w2_S`)

```text
1LG1LA_0LI1RC_0LD1LG_0RK1LD_0RM1RL_1RB1RF_1LH0LA_1RF1LE_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1LM1RO_1RZ1RM
```

## What the proofs compare

- **Exact run and score.** In [the W2 proof](proof/BB15_W2.v.in), `run` starts from the blank tape. After initialization, the first round exhausts the outer list with a block of length `G 41 + 4 = 3*(m+2)`, where `m ≡ 1 (mod 3)`. The machine refills the list with a 3 and `m` copies of 2. The second round gives length `b (m+1) + 2*(m+1) + 2 = 3*j+2`, which takes the halt branch. `BB8.BB15_W2.score_exact` gives **exactly `N = 2*j+2`** ones in the configuration with no outgoing Coq transition. Physically O0 is `1RZ`, writing one on zero, so the final productivity is **`N+1 = 2*j+3`**.
- **Lower bound.** `BB8.BB15_W2.sigma_lower_bound` proves `D(f_14(2)) < N`. Here `f_0(n)=n+1`, `f_(k+1)(n)=f_k^n(n)`, `F_0(n)=f_n(n)`, `F_(k+1)(n)=F_k^n(n)`, and `D(n)=F_n(n)`. Superscripts denote iteration. Thus `D` is the diagonal at ω·2 in this convention.
- **Activity.** [`BB8.BB15_W2_S.twin_W9_J15_w2_S`](proof/BB15_W2_S.v.in) counts both runs to the *same* terminal configuration. W2 reaches the first outer list in 71 steps and the twin in 73. The subsequent sweeps preserve the strict delay. O0 adds one more physical step and one more mark to each run.
- **15-state reference.** [`BB8.Joined15.both_blank_scores`](proof/Joined15.v) joins the upstream `BB15_J15_fw13.score_exact` to [`BB15_W2_cmp.beats_J15_exact`](proof/BB15_W2_cmp.v.in) by identifying the two definitions of `hoc`. With `3*t = hoc 0 14 4 + 29`, J15 has `2*t+1` pre-write ones and a physical score of `2*t+2 ≤ F_15(38) ≤ D(f_14(2)) < N`.
- **14-state reference plus one.** `BB14_M14_fw3x4.score_exact_tnf` gives `N14 = p+a+7` for the actual final pair. [`Phases.exact_upper`](proof/Phases.v) bounds that pair across all four loops to get `N14+1 < F_6(38)`. [`Join.beats_exact_BB14`](proof/Join.v) uses `F_6(38) ≤ F_7(20) ≤ F_13(20) < N`. The paper uses the shorter chain `F_6(38) ≤ D(38) ≤ D(f_14(2)) < N`, from [`Threshold.below_diagonal`](proof/Threshold.v) and `BB15_W2_cmp.W2_bound`. [`BB8.Joined14.both_blank_scores`](proof/Joined14.v) joins the reached terminal counts and proves `(N14+1)+1 < N+1`. The first old-side `+1` is the `1RZ` write at L0. The second allows replacing Z there by a state that scans right over ones and writes one more 1 on the next zero before halting.

## Verification

[Source provenance and template format](../../shared/SOURCES.md). Files ending in `.v.in` refer to pinned upstream passages by path and line range. To keep the reconstructed `.v` files locally, run `sh verify.sh --export-sources NEW_DIRECTORY`.

From **this directory in a repository checkout**, with Coq **8.20.1** (`coqc`, `coqchk`), Python 3 and Git, run:

```sh
sh verify.sh
```

The [build plan](build.txt) names the source modules and the three acceptance theorems. The [checker](../../shared/check_coq.py) fetches only the two pinned Git commits below, compiles in a temporary directory, requires closed `Print Assumptions` reports for the acceptance theorems, and runs `coqchk` on their modules.

| Pinned input | Commit required in the local Git repository |
| --- | --- |
| [meithecatte/BusyCoq](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e): machine semantics and proof library | `bd2e36f6aa204eb011742d2ca6c8741102b2e59e` |
| [jeff87654/busy-beaver](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f): comparison machines, exact-score proofs and hierarchy bounds | `830ef24141c48b7e779e4d8a024440ea6e36c26f` |

For **offline** replay, set both variables to Git repositories containing the indicated commits (the checker reads the pinned Git objects):

```sh
BUSYCOQ_REPO=/path/to/busycoq BB_REPO=/path/to/busy-beaver sh verify.sh
```

The sweep proof adapts [Argon's J16 proof](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB16). The comparisons use [Argon's `J15_fw13` on Jacobzheng's engine](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB15), [Neon's `M14_fw3x4`](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB14), and the [`JZ_UB` comparison library](https://github.com/jeff87654/busy-beaver/blob/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB17/verify_j17/multifile/JZ_UB.v).

© 2026 maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for original material only. Upstream material retains its attribution and terms.
