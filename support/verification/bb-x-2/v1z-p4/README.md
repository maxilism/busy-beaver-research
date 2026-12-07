# V1Z-P4: 22-state two-stage Kirby-Paris Hydra (`W16_BB22_V1Z_P4`)

[Note](../../../markdown/v1z-p4.md) · maxilism

From blank tape `A@0` on $0^\infty$, `W16_BB22_V1Z_P4` halts at `Q1 = 1RZ` with $\Sigma = M_2 + 2 > f_{\varepsilon_0}(f_{\omega \uparrow\uparrow 17}(2) - 4) > f_{\varepsilon_0}^2(16)$. It produces the exact same terminal tape as `W15_BB22_V1Z` in strictly more steps ($+2$ on `F(.)` and `M(#)`, $+318$ on Stage-0 boot).

## Machine table

**Primary (`W16_BB22_V1Z_P4`, `0RB`-TNF):**

```text
0RB1RJ_0RC1LR_0RD1RG_0RE0RS_1LF0LN_0RG1RD_0LP0RH_1RI0RI_1LA1RH_0LL0LK_0LE1LJ_1LM0LM_1LN1LL_1RO1LE_1LF1RC_0LQ0LP_1RA1RZ_1LB0LB_1RT0RT_1LU1RS_0LM1RV_0LH1RU
```

**Mirror twin (`W16_BB22_V1Z_P4_1RB`, `1RB`-TNF, identical $\Sigma$, $-4$ steps):**

```text
1RB0RK_0LC1LQ_0RN0LD_1LE0LE_1RF1LD_0LP1LG_0RI0RH_0RA1RG_1RJ0RJ_1RK1RI_1LL1RA_1RB1LM_0LQ1LC_0RO0RN_1LF1LZ_0LM1RR_0LA0LS_1RP0RP_1LT0LT_1RU1LS_0RJ1LV_0RD1LU
```

## Verify

Run the standalone zero-dependency Python verifier from this directory:

```sh
sh verify.sh
```

Coq formalization: pending.
