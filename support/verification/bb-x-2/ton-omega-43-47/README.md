# TON_OMEGA (43, 44, and 47 states): Full $\psi_0(\Omega_\omega)$ and 3-stage reloader

[Note](../../../markdown/ton-omega-43-47.md) · maxilism

Three total canonical `1RB`-TNF machines compiling the 15-port $\mathbb{N}$-Buchholz core `TON_OMEGA_15B` halt unconditionally in $\Pi^1_1\text{-CA}_0$:
- `BB43_TON_OMEGA_TNF` (`43` states, `0` extra boot states, halt `G0 = 1RZ`): $\Sigma(43) > f_{\psi_0(\psi_{10}(\psi_{10}(\Omega_7)))}(10) > f_{\psi_0(\Omega_\omega)}(10)$.
- `BB44_TON_OMEGA_TNF` (`44` states, `1` extra boot state, halt `E0 = 1RZ`): $\Sigma(44) > f_{\psi_0(\psi_{15}(\Omega_2))}(10) > f_{\psi_0(\Omega_\omega)}(15)$.
- `BB47_TON_OMEGA_STAGE3_TNF` (`47` states, `1` extra boot state + `3`-state cascading reloader, halt `U0 = 1LZ`): $\Sigma(47) > f_{\psi_0(\Omega_\omega)}(f_{\psi_0(\Omega_5)}(10))$.

## Machine tables

**`BB43_TON_OMEGA_TNF` (43 states, `1RB`-TNF, halt `G0 = 1RZ`):**

```text
1RB0RB_0RC1RC_1RD1RB_0RE1Rg_0LF1RV_0LG0LF_1RZ1LH_0LI1LI_0LJ1LH_1RK1RS_0RL0Lb_1RM0Rf_1RN0RL_0RO0RA_0RP1Lr_0LQ1RQ_1LR0Rj_0LS1Lm_1RX0LT_0LU1LU_0LN1LT_1RW1Rh_1LF0RV_0RY1RY_1La1RX_0LK1LK_0Lc1LI_1Le1Ld_0Lc1Lc_0RY0RY_0RD0RD_1RD1RD_1Ri1Ri_0LS1Rh_0Rk1Rk_0Ll1Rj_0RA1Lm_1Ll0Ln_0Lo1LO_1Lp1Lq_0RY1Lo_0Lo1Lo_0LO1LO
```

**`BB44_TON_OMEGA_TNF` (44 states, `1RB`-TNF, halt `E0 = 1RZ`):**

```text
1RB1RN_0RC1RX_0LD1RY_0LE0Lb_1RZ1LF_0LG1LG_0LH1LF_1RI1RO_0RJ0LS_1RK0RW_1RL0RJ_0RM1Li_1RN0RN_0RA1RA_1RP0Lp_0RQ1RQ_1LR1RP_0LI1LI_0LT1LG_1LV1LU_0LT1LT_0RQ0RQ_0RB0RB_1RB1RB_1Ra1Rn_1LD0RY_0Rc0Lk_0Rd0RM_0Rf1Le_0Ld1Ld_0Lg1Rg_1Lh0Rr_0LO1Li_1LL0Lj_0Lk1Ld_1Lm1Ll_0Lk1Lk_0RQ1Lk_1Ro1Ro_0LO1Rn_0Lq1Lq_0Lc1Lp_0Rs1Rs_0LL1Rr
```

**`BB47_TON_OMEGA_STAGE3_TNF` (47 states, `1RB`-TNF, halt `U0 = 1LZ`):**

```text
1RB0LA_0LC1LC_0RD1LB_0LE1Rt_1LF0LF_0LG1LG_1LH1LF_0LI1Ls_0RJ1Lh_0RK0RQ_1RS1RL_0RM1RM_0RN1RL_1LO1Lk_0LP0Rc_1LQ0Lg_0RR0LP_1LU1RI_1LT0Lh_0LR1LT_1LZ1RV_1RX1RW_0RV1RV_0LY1RV_1Rb1La_0LY1LY_0RO1RO_0Rd1RM_1Rf1Re_0Rd1Rd_0LY0LY_0LH0LH_1LS1Li_1Lj1Lj_0Rk1Li_1La0Rl_0Rm1Rm_0Rn1Rl_0Lo0LE_0Lp1Rv_0Rq1Lq_1Rr0LB_0Rk1Rt_1LH1LH_1RD0Ru_0RV1Ro_0Ro1Ro
```

## Verify

With Lean 4.36.0 (`lean` on `PATH`, or `LEAN=/path/to/lean`) and Python 3.10+, run from this directory:

```sh
sh verify.sh
```

This compiles [`TonOmegaProof.lean`](TonOmegaProof.lean) with `lean -DwarningAsError=true` into a temporary directory, audits all `#print axioms` lines (zero `sorryAx`, zero `Lean.ofReduceBool`), and runs [`verify_ton_omega.py`](verify_ton_omega.py) (stdlib-only).

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
