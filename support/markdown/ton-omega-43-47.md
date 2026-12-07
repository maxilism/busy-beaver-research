# BB(43, 2), BB(44, 2), and BB(47, 2): Full $\psi_0(\Omega_\omega)$ Machines (`BB43`–`BB47`)

maxilism · 7 December 2026

From blank tape (`A@0` on $0^\infty$), three total canonical `1RB`-TNF binary Turing machines compiling the 15-port $\mathbb{N}$-Buchholz / Takeuti–Feferman–Buchholz macro-TM `TON_OMEGA_15B` halt unconditionally in $\Pi^1_1\text{-CA}_0 \equiv \mathrm{ID}_{<\omega}$:
- `BB43_TON_OMEGA_TNF` (`43` states, `0` extra boot states, halt `G0 = 1RZ`): Turn 0 launches `0(11, 0)` (`fuel = 1`, Turn 15 reaches `0(11)` with `fuel = 19`), giving $\Sigma(43) > f_{\psi_0(\psi_{10}(\psi_{10}(\Omega_7)))}(10) > f_{\psi_0(\Omega_\omega)}(10)$, exceeding `BO-43.tm` ($f_{\psi_0(\Omega_\omega)}(8)$).
- `BB44_TON_OMEGA_TNF` (`44` states, `1` extra boot state, halt `E0 = 1RZ`): Turn 0 launches `0(16)` (`eff_k = 5`), giving $\Sigma(44) > f_{\psi_0(\psi_{15}(\Omega_2))}(10) > f_{\psi_0(\Omega_\omega)}(15)$.
- `BB47_TON_OMEGA_STAGE3_TNF` (`47` states, `1` extra boot state + `3`-state cascading reloader, halt `U0 = 1LZ`): executes three cascading passes (`0(0) -> 0(6) -> 0(N_2)`), giving $\Sigma(47) > f_{\psi_0(\Omega_\omega)}\!\bigl(f_{\psi_0(\Omega_5)}(10)\bigr)$.

Here $\psi_0(\Omega_\omega)$ is Buchholz's (1986/1987) Takeuti–Feferman–Buchholz ordinal ($\psi_0(\Omega_\omega)[k] = \psi_0(\Omega_k)$) and $f_\alpha$ is Wainer's fast-growing hierarchy. Machine-level window bisimulation, dead-slot avoidance, and blank-tape boot traces for all three machines are kernel-checked in Lean 4.36.0 (`TonOmegaProof.lean`, zero external imports, zero `sorry`, zero `native_decide`).

**Tables.** All three tables are total (`2Q/2Q` slots defined) with `A0 = 1RB` and unique explicit halt `Z`:

- `BB43_TON_OMEGA_TNF` (`43` states `A..Y, a..r`, mirrored, halt `G0 = 1RZ`, boot slots `F1, M0, W0`):

```text
1RB0RB_0RC1RC_1RD1RB_0RE1Rg_0LF1RV_0LG0LF_1RZ1LH_0LI1LI_0LJ1LH_1RK1RS_0RL0Lb_1RM0Rf_1RN0RL_0RO0RA_0RP1Lr_0LQ1RQ_1LR0Rj_0LS1Lm_1RX0LT_0LU1LU_0LN1LT_1RW1Rh_1LF0RV_0RY1RY_1La1RX_0LK1LK_0Lc1LI_1Le1Ld_0Lc1Lc_0RY0RY_0RD0RD_1RD1RD_1Ri1Ri_0LS1Rh_0Rk1Rk_0Ll1Rj_0RA1Lm_1Ll0Ln_0Lo1LO_1Lp1Lq_0RY1Lo_0Lo1Lo_0LO1LO
```

- `BB44_TON_OMEGA_TNF` (`44` states `A..Y, a..s`, mirrored, halt `E0 = 1RZ`, boot slots `D1, K0, a0, b0, b1`):

```text
1RB1RN_0RC1RX_0LD1RY_0LE0Lb_1RZ1LF_0LG1LG_0LH1LF_1RI1RO_0RJ0LS_1RK0RW_1RL0RJ_0RM1Li_1RN0RN_0RA1RA_1RP0Lp_0RQ1RQ_1LR1RP_0LI1LI_0LT1LG_1LV1LU_0LT1LT_0RQ0RQ_0RB0RB_1RB1RB_1Ra1Rn_1LD0RY_0Rc0Lk_0Rd0RM_0Rf1Le_0Ld1Ld_0Lg1Rg_1Lh0Rr_0LO1Li_1LL0Lj_0Lk1Ld_1Lm1Ll_0Lk1Lk_0RQ1Lk_1Ro1Ro_0LO1Rn_0Lq1Lq_0Lc1Lp_0Rs1Rs_0LL1Rr
```

- `BB47_TON_OMEGA_STAGE3_TNF` (`47` states `A..Y, a..v`, unmirrored, halt `U0 = 1LZ`, boot slots `A0, A1, J1, Q0, R1`):

```text
1RB0LA_0LC1LC_0RD1LB_0LE1Rt_1LF0LF_0LG1LG_1LH1LF_0LI1Ls_0RJ1Lh_0RK0RQ_1RS1RL_0RM1RM_0RN1RL_1LO1Lk_0LP0Rc_1LQ0Lg_0RR0LP_1LU1RI_1LT0Lh_0LR1LT_1LZ1RV_1RX1RW_0RV1RV_0LY1RV_1Rb1La_0LY1LY_0RO1RO_0Rd1RM_1Rf1Re_0Rd1Rd_0LY0LY_0LH0LH_1LS1Li_1Lj1Lj_0Rk1Li_1La0Rl_0Rm1Rm_0Rn1Rl_0Lo0LE_0Lp1Rv_0Rq1Lq_1Rr0LB_0Rk1Rt_1LH1LH_1RD0Ru_0RV1Ro_0Ro1Ro
```

**Encoding and `TON_OMEGA_15B` turn law.** Aligned 2-bit blocks encode `. = 00`, `O = 11`, `C = 10`, `# = 01` unmirrored (`BB47`) and `. = 00`, `O = 11`, `C = 01`, `# = 10` mirrored (`BB43`, `BB44`). An $\mathbb{N}$-Buchholz forest $S = [(a_0, b_0), \dots, (a_r, b_r)]$ ($a_0 = b_0 = 0$, $0 \le a_i \le a_{i-1}+1$, $a_i = 0 \implies b_i = 0$, $b_i \in \mathbb{N}$) encodes as
$$\mathrm{enc}(S) := \texttt{O} \cdot \prod_{i=1}^{r} \bigl(\texttt{C}^{a_{i-1}+2-a_i} \cdot \texttt{O}^{b_i+1}\bigr)$$
with optional trailing `C^e` and dormant `#` symbols at `O` positions. For $w = w_{\text{core}}\texttt{C}^e$ ($k = n + e \ge 1$), one macro turn $\Phi_\omega(w, n)$ executes:
- If $r = 0$: halts at `S_L:1(..)` with $k$ trailing `#` blocks (`BB43`/`BB44` leave $\Sigma = k + 1$ ones; `BB47` invokes the reloader).
- If $a_r = 0$: returns $(w_{\text{core}}[:-1], k + 1)$.
- If $a_r > 0, b_r = 0$: locates parent $p = \max\{i < r : a_i = a_r - 1\}$, sets $A_0 = w_{\text{core}}[:s_p]$, $P = w_{\text{core}}[s_p:-1]\,\texttt{C}$, $m_{\text{copy}} = k - 1$, chooses minimal $s \ge m_{\text{copy}}+1$ with $P[s \bmod |P|] = \texttt{O}$, and returns $(A_0 \cdot (P^\infty)[:s+|P|], 1)$.
- If $a_r > 0, b_r > 0$: walks the strict ancestor chain upward from $r$ to the first ancestor $q$ with $b_q < b_r$, sets $A_0 = w_{\text{core}}[:e_q+1]$, $P = w_{\text{core}}[e_q+1:-1]$, $m_{\text{copy}} = k$, chooses minimal $s \ge m_{\text{copy}}+1$ with $P[s \bmod |P|] = \texttt{O}$, and returns $(A_0 \cdot (P^\infty)[:s+|P|], 1)$.

In particular, a 2-node tree `0(k) = O C O^{k+1}` directly represents $\psi_0(\Omega_k)$ in Buchholz's (1987) Hydra calculus. The 15-port core is specified by 53 fused windows (1–3 blocks each). In Lean (`bb43_windows_avoid_boot`, `bb44_windows_avoid_boot`, `bb47_windows_avoid_boot`), every core window executes identically and avoids all boot slots (0 axioms).

**3-state cascading reloader (`BB47`).** Replacing `S_L:1(..)` with a 3-state controller (`bb47_reload_halt_avoid_boot`, `bb47_reload_next_avoid_boot`): when a stage finishes on `[#.]^m . . #^N`, the controller writes `C O` at blocks `(-1, 0)` and inspects block `-2`:
- If block `-2` is `.` ($m = 0$): halts cleanly at `U0 = 1LZ` with $\Sigma = N + 4$ ones.
- If block `-2` is `#` ($m \ge 1$): enters `HEAL_LEAF:0` at block `-1` (`C`), reusing the core's `HEAL_LEAF -> R -> G -> F_CP -> P -> S0` pipeline to produce exact `[#.]^{m-1} \texttt{OCO}^{N+1}\texttt{CC} \mid \texttt{\#} = \texttt{0(N)}\cdot\texttt{C}^2$ (`fuel = 1`) shifted 2 blocks left, leaving the remaining $m - 1$ sentinels untouched.

**Blank-tape boots and checkpoints.** All blank-tape landings are kernel-checked in `TonOmegaProof.lean` and cross-checked through 16 literal binary turns and 300 macro turns:
- `BB43_TON_OMEGA_TNF`: last boot-slot step `642`; Turn 0 at step `1,180` (`bb43_boot_to_turn0`) lands on `0(11, 0)` (`fuel = 1`, `OT = True`); Turn 15 reaches `0(11)` (`fuel = 19`); Turn 20 reaches `0(10(10(8)), 0)`; Turn 300 (`len = 427`, `OT = True`) has untouched closed root $T_0 = \texttt{0(10(10(7(5(6(6(0),0(9(0),1)),0),0(7)),0),0(5)))}$ left of 5 closed trees.
- `BB44_TON_OMEGA_TNF`: last boot-slot step `1,051`; Turn 0 at step `1,174` (`bb44_boot_to_turn0`) lands on `0(16)` (`eff_k = 5`, `OT = True`); Turn 1 reaches `0(15(4))`; Turn 300 (`len = 453`, `OT = True`) has untouched closed root $T_0 = \texttt{0(15(2(4(4(0),0(7)),0),1(0),0(0),0,0),0(3(3(0),0(3(1))),0))}$ left of 6 closed trees.
- `BB47_TON_OMEGA_STAGE3_TNF`: last boot-slot step `38`; step `40` (`bb47_boot_to_q40`) enters `Q_RELOAD` on `.#.#.#.` ($m = 3$ sentinels); Reload 1 launches Stage 1 on `0(0) · C^2` at step `85` (`bb47_boot_to_stage1_turn0`); Stage 1 finishes with $N_1 = 6$ at step `202`; Reload 2 launches Stage 2 at step `301` (`bb47_boot_to_stage2_turn0`) on `#. 0(6) · C^2` (`fuel = 1`, `OT = True`, 1 untouched sentinel); Stage 2 Turn 300 (`len = 482`, `OT = True`) has untouched closed root `0(5(0(4(0), 1)))` left of 6 closed trees; Reload 3 consumes the final sentinel and launches Stage 3 on `0(N_2) · C^2` before halting cleanly.

**Termination and FGH lower bounds.** Because every core and reloader window avoids all boot slots, boot slots are unreachable after boot exit. Every turn of $\Phi_\omega$ on $w \in \mathcal{W}_\omega, n \ge 1$ strictly decreases in Buchholz's (1987) tree-ordinal class $(\mathcal{T}_\omega, D_u)$ (well-founded in $\mathrm{ID}_{<\omega} \equiv \Pi^1_1\text{-CA}_0$), proving unconditional halting of all three machines. On base cases, exact binary halts give `O -> 1`, `OCO -> 6`, `OCOCCO -> 9` (with $H(\texttt{OCOCCO}, k) = 9\lfloor (k+3)/6 \rfloor + 9 \ge \frac{3}{2}k + 6$), and `OCOCO -> 18`, matching the Girard-safe fast-growing hierarchy dominance up to $\psi_0(\Omega_\omega)$. Applying this to the untouched closed roots at Turn 300 gives
$$\Sigma(43) > f_{\psi_0(\psi_{10}(\psi_{10}(\Omega_7)))}(10) > f_{\psi_0(\Omega_\omega)}(10), \qquad \Sigma(44) > f_{\psi_0(\psi_{15}(\Omega_2))}(10) > f_{\psi_0(\Omega_\omega)}(15),$$
and across Stage 2 ($N_2 > f_{\psi_0(\Omega_5)}(10)$) and Stage 3 (`0(N_2)`) on `BB47_TON_OMEGA_STAGE3_TNF`:
$$\Sigma(47) = N_3 + 4 > f_{\psi_0(\Omega_\omega)}\!\bigl(f_{\psi_0(\Omega_5)}(10)\bigr). \quad \square$$

[Verifier](../verification/bb-x-2/ton-omega-43-47/verify_ton_omega.py) and [Lean 4.36.0 proof](../verification/bb-x-2/ton-omega-43-47/TonOmegaProof.lean) (`sh verify.sh`, stdlib-only + Lean 4.36.0).

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
