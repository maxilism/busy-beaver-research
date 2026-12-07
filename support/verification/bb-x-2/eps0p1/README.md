# EPS0P1: 23-state dynamic `$f_{\varepsilon_0+1}$` Hydra (`W16_BB23_EPS0P1`)

[Note](../../../markdown/eps0p1.md) · maxilism

From blank tape `A@0` on $0^\infty$, `W16_BB23_EPS0P1` halts at `O0 = 1RZ` with $\Sigma = N_K/2 + 5 > f_{\varepsilon_0 + 1}(f_{\omega \uparrow\uparrow 5}(2)/2) > f_{\varepsilon_0 + 1}(f_{\varepsilon_0}(4))$.

## Machine table

**Primary (`W16_BB23_EPS0P1`, `1RB`-TNF):**

```text
1RB1LG_0LC1LH_0LE1RD_1RC0RC_0LN1LF_1LR0LG_1LA0LA_0RJ0RI_0RW1RH_1RK0RK_1RL1RJ_1LM1RW_1RQ1LE_0LO0LS_1RZ0LP_0LQ0LL_0LF1LN_1RO1RD_1LT0LT_1RU1LS_0RK1LV_0RG1LU_1RQ0RL
```

**Mirror twin (`W16_BB23_EPS0P1_1LB`, `1LB`-TNF, identical $\Sigma$ and $S$):**

```text
1LB1RG_0RC1RH_0RE1LD_1LC0LC_0RN1RF_1RR0RG_1RA0RA_0LJ0LI_0LW1LH_1LK0LK_1LL1LJ_1RM1LW_1LQ1RE_0RO0RS_1RZ0RP_0RQ0RL_0RF1RN_1LO1LD_1RT0RT_1LU1RS_0LK1RV_0LG1RU_1LQ0LL
```

## Verify

Run the standalone zero-dependency Python verifier from this directory:

```sh
sh verify.sh
```

Coq formalization: pending.
