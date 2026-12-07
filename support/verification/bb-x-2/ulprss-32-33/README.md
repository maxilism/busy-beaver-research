# ULPRSS32_F4 and ULPRSS33_F8: 32- and 33-state $\varphi_\omega(0)$ machines

[Note](../../../markdown/ulprss-32-33.md) · maxilism

From blank tape `A@0` on $0^\infty$, `ULPRSS32_F4` halts at `E1 = 1RZ` with $\Sigma = N_4 + 2 > F_{\varphi_\omega(0)}^2(6)$ and `ULPRSS33_F8` halts at `D1 = 0LZ` with $\Sigma = N_8 + 3 > F_{\varphi_\omega(0)}^5(10^{42})$.

## Machine tables

**`ULPRSS32_F4` (32 states, canonical `1RB`-TNF, halt `E1 = 1RZ`):**

```text
1RB1LU_1LB1RC_1LF1LD_1LC0LE_0LD1RZ_1RG0LD_0LI1LH_1Rd1LG_0RJ1LG_1RK0RL_0RJ0RJ_0RA0RM_1RN1LL_1RO0Rf_0LV1LP_0Rb0LQ_0LR1LR_1RS1LQ_0LW0RT_1RU1Rb_0LW1RN_1Rg0LG_1RX1Lc_1RY1Rg_0LP1Ra_1RY1RY_0RT1RT_0LP1LV_0Re1Re_1Lc1Rd_1RN1LN_0RX1RX
```

**`ULPRSS33_F8` (33 states, canonical `1RB`-TNF, halt `D1 = 0LZ`):**

```text
1RB1LS_0LC1RC_1LF1RD_1LE0LZ_0LG0LF_0LD0LE_0LH0LG_0LI1LM_0RJ1LH_1RK0RL_0RJ0RJ_0RA0RR_1RN1LH_0RO1RO_1LP1RN_0LX1LQ_1Rh0LH_1Re1LL_0LT1Re_1RU1LP_1RV1Rh_0LX1RW_1RV1RV_0Rd0LY_0La1La_1Rb1LY_0LT0Rc_1RS1Rd_0Rc1Rc_1Rg0Rf_1Re1Le_0LQ1LX_0RU1RU
```

## Verify

Run the standalone stdlib-only Python verifier from this directory:

```sh
sh verify.sh
```

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
