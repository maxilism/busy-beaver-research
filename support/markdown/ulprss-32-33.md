# BB(32, 2) and BB(33, 2): `ULPRSS32_F4` and `ULPRSS33_F8`

maxilism · 7 December 2026

From blank tape (`A@0` on $0^\infty$), the 32-state binary Turing machine `ULPRSS32_F4` halts at `E1 = 1RZ` with exact final ones count $\Sigma(\texttt{ULPRSS32\_F4}) = N_4 + 2$, and the 33-state binary Turing machine `ULPRSS33_F8` halts at `D1 = 0LZ` with exact final ones count $\Sigma(\texttt{ULPRSS33\_F8}) = N_8 + 3$, satisfying
$$\Sigma(32) > F_{\varphi_\omega(0)}\!\bigl(F_{\varphi_6(0)}(6)\bigr) = F_{\varphi_\omega(0)}^2(6), \qquad \Sigma(33) > F_{\varphi_\omega(0)}^5\!\bigl(10^{42}\bigr),$$
where $\varphi_\omega(0) = \sup_{k<\omega}\varphi_k(0) = \psi_0(\Omega^\omega)$ with $\varphi_\omega(0)[x] = \varphi_x(0)$ and shifted fast-growing hierarchy $F_0(x) = x + 1$, $F_{\alpha+1}(x) = F_\alpha^{x+1}(x)$, $F_\lambda(x) = F_{\lambda[x]}(x)$ (so $F_\alpha(x) \ge f_\alpha(x)$ for all $\alpha \le \varphi_\omega(0)$, $x \ge 1$). Both bounds exceed prior fixed-jump LPrSS bounds at 32, 34, and 35 states ($\varphi_4(0)$ and $\varphi_5(0)$).

**Tables.** Both tables are canonical `1RB`-TNF (`A0 = 1RB`, unique halt `Z`, all states visited in strict first-visit order from `A@0`, logical tape oriented right-to-left on physical coordinates, i.e., `physical = -logical`):

- `ULPRSS32_F4` (`32` states `A..Y, a..g`, `64/64` active slots, halt `E1 = 1RZ`):

```text
1RB1LU_1LB1RC_1LF1LD_1LC0LE_0LD1RZ_1RG0LD_0LI1LH_1Rd1LG_0RJ1LG_1RK0RL_0RJ0RJ_0RA0RM_1RN1LL_1RO0Rf_0LV1LP_0Rb0LQ_0LR1LR_1RS1LQ_0LW0RT_1RU1Rb_0LW1RN_1Rg0LG_1RX1Lc_1RY1Rg_0LP1Ra_1RY1RY_0RT1RT_0LP1LV_0Re1Re_1Lc1Rd_1RN1LN_0RX1RX
```

- `ULPRSS33_F8` (`33` states `A..Y, a..h`, `66/66` active slots, halt `D1 = 0LZ`):

```text
1RB1LS_0LC1RC_1LF1RD_1LE0LZ_0LG0LF_0LD0LE_0LH0LG_0LI1LM_0RJ1LH_1RK0RL_0RJ0RJ_0RA0RR_1RN1LH_0RO1RO_1LP1RN_0LX1LQ_1Rh0LH_1Re1LL_0LT1Re_1RU1LP_1RV1Rh_0LX1RW_1RV1RV_0Rd0LY_0La1La_1Rb1LY_0LT0Rc_1RS1Rd_0Rc1Rc_1Rg0Rf_1Re1Le_0LQ1LX_0RU1RU
```

**Macro encoding and 27-state core.** Both machines embed the same 27-state unbounded-jump difference-stack LPrSS (`ULPRSS`) binary core with zero dedicated boot states (`5` extra counter/reflection states in `ULPRSS32_F4`; `6` extra counter/boot-hook states in `ULPRSS33_F8`). Aligned logical 2-bit blocks $(2b-1, 2b)$ encode `00='.'`, `11='O'`, `01='C'`, `10='#'` (physically reversed by mirroring). Macro ports (`1RB`-TNF state labels):

| Macro port | `S0:1` | `S1:1` | `M:1` | `SKP:1` | `P:0` | `F:0` | `B:1` | `RET:1` | `G:0` | `R:1` |
|---|---|---|---|---|---|---|---|---|---|---|
| `ULPRSS32_F4` | `K` | `L` | `N` | `a` | `G` | `Q` | `T` | `X` | `c` | `e` |
| `ULPRSS33_F8` | `K` | `L` | `e` | `W` | `H` | `Y` | `c` | `U` | `P` | `O` |

All 34 internal `ULPRSS` core windows replay with strict 1- or 2-block confinement and global left-wall bound $\min(\text{logical pos}) \ge -3$; sentinel block `.` occupies logical cells $(-3,-2)$ and the binary pass counter occupies cells $\le -4$, remaining untouched during every pass.

An integer sequence $(a_0,\dots,a_{m-1})$ with $a_0=0$ and $a_i\ge 0$ is difference-encoded over $\{O,C\}$ as $w = O\prod_{i=1}^{m-1} e(a_i - a_{i-1})$, where $e(\delta) = CO^{\delta+1}$ for $\delta\ge 0$ and $e(\delta) = C^{-\delta+1}O$ for $\delta < 0$ (dormant `#` symbols in the word behave identically to `O`). With $n\ge 1$ fuel `#` blocks to the right and $e\ge 0$ trailing `C` blocks ($w = w_{\text{core}}C^e$, $k = n + e$), one `ULPRSS` turn:
- terminates at `S1:1` (logical cell `-2`) with tape `[counter] 00 00 (10)^N` ($N = k$) if $|w_{\text{core}}|=1$;
- maps $(w_{\text{core}}, k) \to (w_{\text{core}}[:-1], k+1)$ if $a_{\text{last}} = 0$;
- otherwise locates parent $p = \max\{i < m-1 : a_i < a_{\text{last}}\}$, sets $A_0 = w_{\text{core}}[:v_{p+1}]$, period $P = w_{\text{core}}[v_{p+1}:-1]$ ($m_{\text{copy}} = k$) if $p = m-2$ or $P = w_{\text{core}}[v_{p+1}:-1]\,CO$ ($m_{\text{copy}} = \max(k-2, 0)$) if $p < m-2$, picks the smallest $s \ge m_{\text{copy}}+1$ with $P[s \bmod |P|] = O$, and writes $w' = A_0 \cdot (P^\infty)[:s+|P|]$ with fuel $n' = 1$.

**Zero-state reflection portal (`ULPRSS33_F8`).** Under `00='.'`, `11='O'`, `01='C'`, `10='#'`, flipping bit 1 maps `# -> O` and `. -> C` identically. In the 27-state core, `R:1` (`O` in `ULPRSS33_F8`) executes `O(0) = 1LP` (logical right) in 1 step, giving `R:1('.') -> C R G:0` with zero added states. Starting `P:0` on `. # . #^{N-1} .` ($N\ge 2$) executes a 6-step periodic block sweep (`P:0('#') -> O L R:1`, `R:1('.'/'#') -> C/O R G:0`, `G:0('O') -> # R P:0`) rewriting `. #^{N-1}` to `C O^{N-2} #`, then `P:0('.') -> # L S0:1` (`3` steps), producing `[0, N-2]` (`n=1`) in $6N - 3$ steps.

**All-$N$ reflection laws, halts, and blank-tape boots.**
- `ULPRSS32_F4`:
  - *Visits 1–3 ($\forall N\ge 1$):* From `S1:1@-2` with 2-bit counter `c in {00,01,10}` at $(-5,-4)$, preamble (`12` steps, $\max\text{log}\le 4$) + $(N-2)$ iterations of the 2-step `D/C` block loop + right turnaround (`8` steps, $\min\text{log}\ge 2N$) take exact $2N+16$ steps (and $18$ steps for $N=1$), incrementing `c -> c+1` and launching `[0, N-1]` (`n=1`).
  - *Visit 4 ($\forall N\ge 0$):* From `c = 11`, halts in `6` steps at `E1 = 1RZ` with exact $\Sigma = N_4 + 2$.
  - *Blank-tape boot:* `610` literal steps from `A@0` complete Pass 1 ($t=42, N_1=3$), Visit 1, Pass 2 (`[0,2]`, $t=576, N_2=10$), and Visit 2 (`01 -> 10`), entering Pass 3 on `[0, 9]` (`n=1`, `c=10`). Running `400` literal binary turns (`5,850,152` steps, $\min\text{log}=-3$) reaches span $S = 413$ with sequence prefix `[0, 7, 14, 14, ..., 14]` (`10` copies of `14`).
- `ULPRSS33_F8`:
  - *Visits 1–7 ($\forall N\ge 2$):* From `S1:1@-2` with 3-bit counter `c in {000..110}` at $(-6,-5,-4)$, preamble (`11` steps, or `13` on Visit 4 `011 -> 100`, $\max\text{log}\le 3$) + $(N-1)$ iterations of the 6-step `P:0` portal loop + `3`-step turnaround take exact $6N+8$ steps ($6N+10$ on Visit 4), incrementing `c -> c+1` and launching `[0, N-2]` (`n=1`).
  - *Visit 8 ($\forall N\ge 0$):* From `c = 111`, halts in `5` steps at `D1 = 0LZ` with exact $\Sigma = N_8 + 3$.
  - *Blank-tape boot:* `216` literal steps from `A@0` complete Pass 1 ($t=20, N_1=3$), Visit 1, Pass 2 (`[0,1]`, $t=174, N_2=6$), and Visit 2 (`001 -> 010`), entering Pass 3 on `[0, 4]` (`n=1`, `c=010`). Running `400` literal binary turns (`993,422` steps, $\min\text{log}=-3$) reaches span $S = 399$ with sequence prefix `[0, 2, 4, 5, 4, 5, 3]`.

**Termination.** Every `ULPRSS` turn preserves $n\ge 1$, preserves $\max_i (a_{i+1}-a_i) \le d_0$, and executes a strict LPrSS step-down inside $\mathrm{LPrSS}_{d_0}$ (ordinal strictly decreasing below $\varphi_{d_0}(0) < \varphi_\omega(0)$; see [LPrSS self-reflection proof](../verification/bb-x-2/lprss-reflect-25-32/PROOF.md)). Hence every pass starting on `[0, d]` terminates at `S1:1@-2` with $N\ge 1$ ($N\ge 2$ whenever $d\ge 1$), so both machines execute all passes and halt unconditionally.

**FGH lower bounds.** Set span $S := |w| + n$. Non-zero turns increase $S$ by at least $+1$ and retain every complete prefix of $A_0 P^\infty$ of word length $\le S$; `a_last = 0` preserves $S$ and deletes one vertex, so any prefix $(Y, y)$ with $0 \le y < x$ is reached with $S' \ge S$. For any $m$-vertex sequence with upward jumps $\le r$ and $R := 2r + 2$, exact difference-encoding length satisfies $L(v) < Rm$ and $L(v,0) < Rm$.

1. *3-vertex multiplier ($c = 7/6$):* Fix $a\ge 1$ and prefix $A_0$ ending at $h_0\in\{0,a\}$. From $(A_0, h_0+a, h_0+1)$ with $u := S - |A_0| \ge 2a+4$, one expansion creates $q = \lfloor u/(2a+4)\rfloor \ge 1$ copies of $(h_0+a, h_0)$ (period length $2a+4$); lowering each $h_0+a$ through $h_0+1$ adds $\ge a$ turns plus $+1$ from the expansion, so $6(u_{\text{new}}-u) - u \ge q(4a-4) + 6 - \mathrm{rem} > 0$, giving $u_{\text{new}} > \frac{7}{6}u$.
2. *4-vertex blowup and stack simulation:* Unrolling (1) across $k = \lfloor (S - |A_0|)/M_B\rfloor \ge 1$ copies of a pattern $B$ of length $M_B$ gives $S_{\text{new}} - |A_0| > 7 M_B(c^k - 1)$. For $(Y, 0, r, 2r, 3r)$ with $|Y|=p$, $M_B = 2R+2$, whenever $S \ge 400 R^2$ and $Rp \le S/2$, we have $k \ge 66R \ge 264$, yielding $S_{\text{new}} > 14R(c^k-1) > 216 R^3(k+1)^3 > S^3$ (base $14(c^{264}-1) > 265^5$, step $c > (266/265)^5$, $216/66^2 < 1$). Consequently, on $X = Q_0 Q_1$ ($Q_0 = (0, r, \dots, x_0 r)$, $M = 2x_0+2$, $b = 2x_0+3$), the invariant
   $$S \ge \max\{400 R^2,\; 8 R b^2 (M+4)\}$$
   is preserved across the full $\mathrm{LPrSS}_r$ stack simulation, giving $N_{\text{out}} = S_{\text{out}} - 1 > F_{\varphi_r(0)}(x_0) + 100$.
3. *Uniform $[0, d]$ amplification ($\forall d \ge 24$):* Set $a = d-2 \ge 22$, $r = d-3 \ge 21$, $R = 2a$. Exact Turn $3d+2$ reaches $[0, a, (2a)^{a+5}]$ with $S = 4a+15$. Dropping copies $a+5 \dots 6$ yields $S_0 \ge 2a^2+4a+15$; Copy #5 ($M_B = 2a+8$, $k_1 \ge a-3$) gives $S_1 > (a+3) + 7(2a+8)(c^{a-3}-1)$; Copy #4 ($M_B = 2a+6$, $k_2 \ge 5a$ for $a\ge 22$) gives $S_2 > 7(2a+6)(c^{5a}-1) > 128(a+2)^4$, which exceeds $\max\{400 R^2, 8 R b^2(M+4)\}$ at $x_0 = r$. Expanding $[0,a]$ reaches $Q_0 Q_1$ with $S \ge S_2$, hence $N_{\text{out}} > F_{\varphi_{d-3}(0)}(d-3) + 100 = F_{\varphi_\omega(0)}(d-3) + 100$.
4. *Concrete passes:*
   - `ULPRSS32_F4`: From Turn 400 of Pass 3 ($S=413$, $a=7, r=6, R=14$), Copy #5 ($M_B=22, k_1=18$) gives $S_1 \ge 2326$ and Copy #4 ($M_B=20, k_2=115$) gives $S_2 > 6.9 \times 10^9 > 453{,}600$, yielding $N_3 > F_{\varphi_6(0)}(6) + 100$. Visit 3 reflects to $[0, N_3-1]$ ($d \ge 24$); by (3), Pass 4 gives $N_4 > F_{\varphi_\omega(0)}(N_3-4) > F_{\varphi_\omega(0)}(F_{\varphi_6(0)}(6)) = F_{\varphi_\omega(0)}^2(6)$, so $\Sigma(32) = N_4 + 2 > F_{\varphi_\omega(0)}^2(6)$.
   - `ULPRSS33_F8`: From Turn 400 of Pass 3 ($S=399$, prefix $[0,2,4,5,4,5,3]$), reaching $[0,2,4,5,4,3]$ ($M_B=14, k_1=28$) gives $S_1 \ge 7248$ and $[0,2,4,5,3]$ ($M_B=12, k_2=603$) gives $S_2 > 1.9 \times 10^{42}$, so $N_3 > 10^{42} + 100$. Five reflections $N_i \mapsto [0, N_i-2]$ via (3) give $N_8 > F_{\varphi_\omega(0)}^5(10^{42})$ and $\Sigma(33) = N_8 + 3 > F_{\varphi_\omega(0)}^5(10^{42})$. $\square$

[Verifier](../verification/bb-x-2/ulprss-32-33/verify_ulprss.py) (`sh verify.sh`, stdlib-only).

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
