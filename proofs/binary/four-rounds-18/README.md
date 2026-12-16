# R4-5D: four rounds to halt on the blank tape

[Note](../../../papers/binary/r4-5d.pdf) · maxilism

The canonical 18-state R4-5D machine halts with strictly more ones than both `BB18_roromachine14` and `R18c`. The `0RB` twin takes **one more step** and leaves the same head-relative terminal tape.

## Standard machine tables

Start in A on a two-way all-zero tape. States A through R are separated by underscores. Within a state, the triples for read-0 and read-1 give the bit to write, head motion and next state. Z halts.

**R4-5D** (`W14_BB18_R4_5D`, canonical `tm`):

```text
1RB1RA_0RC1LA_1LD1LF_0RE1RM_0LF1RE_0LJ1LG_0LG0LH_1LI1LH_0RA1LD_1RD0LK_1RZ1LL_1RG1LJ_1RO0RN_1RM1RN_1RL1LP_0RM0LQ_0RD1LR_0RR1LP
```

**Activity twin** (`tm_0RB`):

```text
0RB1LE_1RC1RB_0RD1LB_1LE1LG_0RF1RM_0LG1RF_0LJ1LH_0LH0LI_1LA1LI_1RE0LK_1RZ1LL_1RH1LJ_1RO0RN_1RM1RN_1RL1LP_0RM0LQ_0RE1LR_0RR1LP
```

**roromachine14** (`BB18_roro`, credited to roromachine14 and Gemini in the [bbchallenge Champions runtime table](https://wiki.bbchallenge.org/wiki/Special:PermanentLink/12372)):

```text
1LB0LM_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1LE_1RH1RI_0RH0RC_0RJ1RH_1LQ0RK_1RZ1RL_1LH1RJ_1LA1LM_0LA0RO_0LC1RP_0LA1RN_0LR1LA_0RI1LR
```

**R18c** (`BB8.BB18_R18c.tm`, core-named A-start table):

```text
1LH0LG_0LI1RC_0LD1LA_0RE1LD_0RH1RL_1RB1RF_1LA1LG_1RF1RM_1LJ1LI_0LK1LI_1RL1RE_0RL0RF_0LN1RM_1LQ0LO_0LR1LP_1LQ1LN_1LF0LM_0RC1RZ
```

## Runs, counts and theorems

`N` counts ones in BusyCoq's terminal configuration, **before** the physical `1RZ` instruction. `σ` counts ones after the write and right move. The five detours are five changed table entries after a mirror and state renaming. R4-5D makes **four rounds**, with successive decision residues `2 → 2 → 0 → 0 → 1` modulo three. The roromachine14 run makes **two**, `0 → 0 → 1`. At the final decision the respective lengths are `3k₄ + 1` and `3r₂ + 1`.

| Machine | Pre-write `N` | Final slot | Physical `σ` |
|---|---:|---|---:|
| R4-5D, either twin | 2k₄ + 1 | K0 = `1RZ` | 2k₄ + 2 |
| roromachine14 | 2r₂ + 1 | K0 = `1RZ` | 2r₂ + 2 |
| R18c | 2(j + 1) + 1 | R1 = `1RZ` | 2(j + 1) + 1 |

- [5D machine proof](proof/BB18_R4_5D.v.in): `New18.BB18_R4_5D.score_exact` and `BB18_roro_score_exact` in the same module give the exact run parameters and tape counts. `New18.BB18_R4_5D.beats_BB18_roromachine14_exact` proves `N(roro) + 1 < N(5D)` for the actual blank runs. `New18.BB18_R4_5D.twin_0RB_strict_steps` gives the same terminal configuration in `n` versus `n + 1` steps. Including the final instruction on both sides preserves that difference.
- [Joined18.v](proof/Joined18.v): `New18.Joined18.beats_R18c_blank` gives `n < m + 1` for blank-to-halt witnesses of R18c (`n`) and R4-5D (`m`). The machines have separate Coq state types (`BB8` and `New18`). Their arithmetic hierarchy functions agree by definition. The inequality is physical because R18c writes on a one and R4-5D on a zero.
- The bounds used to order the exact counts are `σ(roro) ≤ T²(b) ≤ T⁴(b) < N(5D)` and `σ(R18c) ≤ T²(f₅(2)) ≤ T²(b)`. Here `T = f_{ω·2}`, `b = f_{ω+13}(11)`, and powers denote iteration.
- The separate [G45 note](../../../papers/binary/g45.pdf) and [proof bundle](../productivity-16-17/) prove `σ(G45Q17) + 1 < σ(5D)` for the canonical table.

## Verify

[Source provenance and template format](../../shared/SOURCES.md). Files ending in `.v.in` refer to pinned upstream passages by path and line range. To keep the reconstructed `.v` files locally, run `sh verify.sh --export-sources NEW_DIRECTORY`.

From this directory in a repository checkout, with **Coq 8.20.1** (`coqc` and `coqchk`), **Python 3** and **Git** on `PATH`, run:

```sh
sh verify.sh
```

The [replay driver](../../shared/check_coq.py) fetches only the two pinned commits below. It compiles the sources in [build order](build.txt), checks that the three named acceptance theorems are closed under the global context, and runs `coqchk` on their modules.

- [meithecatte/BusyCoq](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e), `bd2e36f6aa204eb011742d2ca6c8741102b2e59e`: machine semantics, mirror and permutation libraries.
- [jeff87654/busy-beaver](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f), `830ef24141c48b7e779e4d8a024440ea6e36c26f`: [R18c (found by the upstream project, with a Coq proof by Argon)](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB18/verify_r18c). The replay imports `BB8.BB18_R18c.score_exact` and `BB8.BB19_J19sq_cmp.R18c_count_ub` from the pinned [19-state comparison sources](https://github.com/jeff87654/busy-beaver/tree/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB19/verify_j19sq/multifile).

For **offline verification**, supply two local Git repositories containing the corresponding commits. The driver reads the pinned objects, regardless of the checked-out branches:

```sh
BUSYCOQ_REPO=/path/to/busycoq BB_REPO=/path/to/busy-beaver sh verify.sh
```

© 2026 maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for original material only. Upstream material retains its attribution and terms.
