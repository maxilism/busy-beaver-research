# BPSS_NOPOP (40, 41, and 42 states): $\mathrm{LVO}$ to $\psi_0(\Omega_1 \uparrow\uparrow 88)$

[Note](../../../markdown/bpss-40-42.md) · maxilism

Three strictly disjoint canonical `1RB`-TNF machines compiling `BPSS_NOPOP_14x4` (`35`-state and `36`-state cores with `5`- and `6`-state boots, zero modified dead slots) halt unconditionally in $\mathrm{ID}_1$ with:
- `BB40_BPSS35_LVO` (`40` states, halt `K0 = 1LZ`): Turn 0 $= \mathrm{LVO} = \psi_0(\Omega_1 \uparrow\uparrow 3)$ (`eff_k = 9`), $\Sigma(40) > F_{\psi_0(\Omega_1 \uparrow\uparrow 2)}(10)$.
- `BB41_BPSS36_O1_59` (`41` states, halt `o0 = 1LZ`): Turn 0 $= \psi_0(\Omega_1 \uparrow\uparrow 59)$, $\Sigma(41) > F_{\psi_0(\Omega_1 \uparrow\uparrow 58)}(10)$.
- `BB42_BPSS36_O1_88` (`42` states, halt `q0 = 1RZ`): Turn 0 $= \psi_0(\Omega_1 \uparrow\uparrow 88)$ (`eff_k = 2`), $\Sigma(42) > F_{\psi_0(\Omega_1 \uparrow\uparrow 87)}(10)$.

## Machine tables

**`BB40_BPSS35_LVO` (40 states, `1RB`-TNF, halt `K0 = 1LZ`):**

```text
1RB1RA_1LC1RD_1LA1LC_0RF0RE_0LA1RB_1LG1Rb_1LH1LH_1Ln0LI_0LJ0LJ_0LK0Lo_1LZ1LL_1LK1LM_0LN0LN_0RW1LO_1RP0RN_0RS1RQ_0RP1RR_0RQ1Ld_0Lg0LT_0LU1Rm_1LV0RH_0LW1LX_1Rj1LV_0LV0RY_0Li1Ra_1RF0Rk_0RF1Rc_0Rb0LU_0Rj1Re_0Rd0Lf_0Lg1Lg_0Lf1Lh_0Lg0LY_0Rc1LL_0Ra1Rd_0Rm1Ll_1LP0Rc_0RT1Rk_0LV1LH_0LY0LY
```

**`BB41_BPSS36_O1_59` (41 states, `1RB`-TNF, halt `o0 = 1LZ`):**

```text
1RB1RA_1LC0RD_1LA1LC_1RF1RE_0RA1RB_0LG1LG_0LF1LH_0LG0LI_0LJ1Rh_0RS1LK_1LJ1LL_0LM0LM_0Rd1LN_0RS1RO_0RR1RP_0RO1RQ_0RP0LF_0RG0Rk_0RU1LT_1RM0Li_0RV1RS_0LW1RU_1RX1RX_1LY0La_1RS1LX_0Lb0Lb_0Lo0Lc_0LI0LI_1Re1Li_0Rh1Rf_0Re1Rg_0Rf0LF_1RV0Rk_0Ld1Lj_0Li0RI_0Rl0Ln_0Rm1Rk_1Lp1Rl_1Rm1Li_1LZ1LK_1Rk0Lm
```

**`BB42_BPSS36_O1_88` (42 states, `1RB`-TNF, halt `q0 = 1RZ`):**

```text
1RB1RA_1LC1LB_1RA1RD_1RB1LE_0RG0LF_1LC1LD_0RH1RH_0RG1RI_0RH0RJ_0RK1Li_0LT1RL_1RK1RM_0RN0RN_0Le1RO_0LT1LP_0LS1LQ_0LP1LR_0LQ0RG_0LH0Ll_0LV1RU_1LN0Rj_0LW1LT_0RX1LV_1LY1LY_1Ra0Rb_1LT1RY_0Rc0Rc_0Rq0Rd_0RJ0RJ_1Lf1Rj_0Li1Lg_0Lf1Lh_0Lg0RG_1LW0Ll_0Re1Rk_0Rj0LJ_0Lm0Ro_0Ln1Ll_1Rp1Lm_1Ln1Rj_1Ll0Rn_1RZ1RL
```

## Verify

Run the standalone stdlib-only Python verifier from this directory:

```sh
sh verify.sh
```

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
