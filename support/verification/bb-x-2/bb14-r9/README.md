# BB14-R9: 14-state 9-stage `$f_{\omega+3}^9$` machine (`BB14_W16_R9`)

[Note](../../../markdown/bb14-r9.md) · maxilism

From blank tape `A@0` on $0^\infty$, `BB14_W16_R9` halts at `A1 = 1RZ` with $\Sigma > f_{\omega+3}^8(f_{\omega+2}^3(f_\omega(4))) > f_{\omega+3}^9(3)$, exceeding `M14_fw3x4` ($> f_{\omega+3}^4(f_\omega(4))$) by five full $f_{\omega+3}$ stages.

## Machine table

**Primary (`BB14_W16_R9`, canonical `0RB`-TNF, start `A@0`, halt `A1 = 1RZ`):**

```text
0RB1RZ_1LC0RG_1LD0LD_0LE0LK_1LF1LE_1RG0LE_1RH1RG_1RL1RI_0LJ1LF_0RK1LJ_0LD1RB_1RM0LN_1RA0LE_1RD1LL
```

**Core-order form (`SUP_R3_J_D0_1RK`, start `N@0`, halt `N1 = 1RZ`):**

```text
1RB1RH_1RL0LD_0LK1RJ_1RK1LB_1LF1LE_1RG0LE_1RA1RG_0LI1LF_0RC1LI_1LM0RG_0LE0LC_1RN0LE_1LK0LK_0RJ1RZ
```

## Verify

Run the standalone zero-dependency Python verifier from this directory:

```sh
sh verify.sh
```

Coq formalization: pending.
