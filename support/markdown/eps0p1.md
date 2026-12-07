# BB(23, 2): `W16_BB23_EPS0P1`

maxilism · 6 December 2026

From blank tape (`A@0` on $0^\infty$), the 23-state binary Turing machine `W16_BB23_EPS0P1` halts at `O0 = 1RZ` with
$$\Sigma(\texttt{W16\_BB23\_EPS0P1}) = \frac{N_K}{2} + 5 > f_{\varepsilon_0 + 1}\!\left(\frac{f_{\omega \uparrow\uparrow 5}(2)}{2}\right) > f_{\varepsilon_0 + 1}\!\left(f_{\varepsilon_0}(4)\right) > f_{\varepsilon_0}^3\!\left(f_{\omega^{\omega^3+1}}(2)\right),$$
exceeding the previous 23-state bound (fixed 3-pass counter on depth-5 seed) by an ordinal level ($\varepsilon_0 \to \varepsilon_0 + 1$).

**Tables.** Primary (`W16_BB23_EPS0P1`, `1RB`-TNF, 46/46 active slots, halt `O0 = 1RZ`):

```text
1RB1LG_0LC1LH_0LE1RD_1RC0RC_0LN1LF_1LR0LG_1LA0LA_0RJ0RI_0RW1RH_1RK0RK_1RL1RJ_1LM1RW_1RQ1LE_0LO0LS_1RZ0LP_0LQ0LL_0LF1LN_1RO1RD_1LT0LT_1RU1LS_0RK1LV_0RG1LU_1RQ0RL
```

Exact `L <-> R` mirror twin (`W16_BB23_EPS0P1_1LB`, `1LB`-TNF, identical $\Sigma$ and $S$, used below):

```text
1LB1RG_0RC1RH_0RE1LD_1LC0LC_0RN1RF_1RR0RG_1RA0RA_0LJ0LI_0LW1LH_1LK0LK_1LL1LJ_1RM1LW_1LQ1RE_0RO0RS_1RZ0RP_0RQ0RL_0RF1RN_1LO1LD_1RT0RT_1LU1RS_0LK1RV_0LG1RU_1LQ0LL
```

**Macro encoding.** Aligned 2-bit blocks $[2b,2b+1]$ encode `00='.'`, `01='0'`, `10='#'`, `11='1'`. Macro ports (`state:entry_bit`, `1LB` twin):

| Macro | `B` | `E` | `F` | `G` | `M` | `P` | `R` | `S` |
|---|---|---|---|---|---|---|---|---|
| Port (`1LB`) | `K:1` | `W:1` | `S:0` | `E:0` | `U:0` | `G:0` | `C:1` | `H:1` |

All 28 non-halt rules of `bb21-o-core` replay bit-for-bit (`tot28=73`, $F(111000,1)=30$ in `10,166` steps); `G(#)` exits to the sweep controller. Define $w_m := 1^m 00 10 10 (010)^{m-2}$ ($m\ge 2$, balanced depth-$m$ Dyck word containing $1^m 0^m$ as a sub-Hydra). Write $L\ [E:.]\ R$ for state `W` at cell `1` of blank block `0` (`[0,1]=00`), and $F(w,f)$ for the final fuel $N$ in $[E:.]\ .\#^N$ from $[E:.]\ w.\#^f$.

**Boot ($t=0\dots 4{,}202$).** From `A@0`, `W16_BB23_EPS0P1_1LB` visits `45/46` slots in strict TNF order (`A..W`) through `0#.. [E:.] 10` (`t=39`), `01#.0.0.. [E:.] 10` (`t=135`), `11..# [E:.] .######` (`t=212`), `11. [E:.] 1########` (`t=224`), to `11. [E:.] w_8 . ##` (`t=4{,}202`, `len=32`, depth `8`, fuel `2`, `54` ones).

**Even-fuel invariant.** Any depth-$\ge 2$ Dyck reduction on `bb21-o-core` stays at $\min h=0$ (left tape $X$ untouched) and passes through a unique last depth-2 configuration $(10)^a 1100.\#^f$. Under `bb21-o-core`, $(10)^a 1100.\#^f \to (10)^{a+\lfloor f/2\rfloor+2}.\#\#$ (resets fuel to `2`, verified for $a\in[0,3], f\in[0,7]$), and $u\,10.\#^g \to u.\#^{g+2}$ adds $+2$. Thus $F(w,f)=2a+2\lfloor f/2\rfloor+6\ge 6$ is unconditionally even. From boot, `11. [E:.] w_8 . ##` exits at `11. [E:.] . #^{M_1}` with $M_1 = F(w_8,2) > F(1^8 0^8,2) > f_{\omega \uparrow\uparrow 5}(2) > 2f_{\varepsilon_0}(4)$ even.

**`#`-reloader and tower expansion.**
- *Local reload ($\forall N\ge 0$):* `X.# [E:.] . #^N` $\xrightarrow{12\text{ steps},\ h\in[-3,3]}$ `X [E:.] 1 #^{N+2}` (never reads $\le -4$ or $\ge 4$).
- *Expansion ($\forall m=N+2\ge 4$):* `X [E:.] 1 #^m` $\xrightarrow{\min h=0}$ `X [E:.] w_m . ##` (induction via local peel-back `a [E:c] 1^k 0^k #^{r+1} . # -> [E:a] 1^{k+1} 0^{k+1} #^r . #`, $\min h=-1$; 126 instances and full runs $m=4\dots 12$ verified).

**Law 1 — linear-time $f_{\varepsilon_0+1}$ sweep ($\forall k\ge 1$).**
$$\texttt{11. [E:.] . \#}^{2k} \xrightarrow{12k + 161\text{ steps}} \texttt{1.(.#)}^{k+1}\ \texttt{[E:.]\ .\#\#\#\#\#\#}.$$
Relative to `[0,1]` with `#^{2k}` starting at cell `4`:
- *Seg 1 (prefix, `28` steps, $h\in[-8,3]$):* Exits `G@-5`, ones $\{-7,-4,-2,0,2\}\cup\{4+2i:0\le i<2k\}$.
- *Seg 2 (fill, `4k+8` steps):* `G0=1RA, A1=1RG` (`+2` per `2` steps, `2k+4` reps) fills $[-5,4k+2]$ with `1` to `G@(4k+3)`.
- *Seg 3 (right turn, `4` steps, $h\in[4k+3,4k+4]$):* Local to `11[G:0]00`; exits `I@(4k+3)` writing `1` at `4k+3`.
- *Seg 4 (flip, `4k+8` steps):* `I1=1LH, H1=0LI` (`-2` per `2` steps, `2k+4` reps) clears even cells in $[-4,4k+2]$ to `I@-5`.
- *Seg 5 (left turn, `8` steps, $h\in[-9,-5]$):* Writes `1` at `-9,-8` and `0` at `-7`; exits `O@-5`.
- *Seg 6 (chunk writer, `4k+8` steps):* `O1=0RP, P0=0RQ, Q1=1RN, N0=0RO` (`+4` per `4` steps, `k+2` reps) writes `0010` per chunk (`(.#)`) to `O@(4k+3)`.
- *Seg 7 (suffix, `97` steps, $h\in[4k-1,4k+15]$):* Clears `4k+1`, writes `.######` at `4k+3..4k+13`, exits `W@(4k)`. Total: $28+3(4k+8)+4+8+97=12k+161$.

**$K$-stage cascade.** Applying Law 1 to $2k=M_1$ creates $K=M_1/2+1$ reloader chunks `1.(.#)^K [E:.] .######` ($N_0=6$). Chunk 1 yields $N_1=F(w_8,2)=M_1$ (even). Each chunk $i=2\dots K$ produces even $N_i=F(w_{N_{i-1}+2},2) > f_{\omega \uparrow\uparrow (N_{i-1}-1)}(2) > 2f_{\varepsilon_0}(N_{i-1}-2)+2$, leaving `1. [E:.] . #^{N_K}` with $N_K$ even and
$$\frac{N_K}{2} > f_{\varepsilon_0}^{M_1/2}(M_1-2) > f_{\varepsilon_0}^{M_1/2}(M_1/2) = f_{\varepsilon_0+1}(M_1/2) > f_{\varepsilon_0+1}\!\left(\frac{f_{\omega \uparrow\uparrow 5}(2)}{2}\right) > f_{\varepsilon_0+1}\!\left(f_{\varepsilon_0}(4)\right).$$

**Law 2 — final halt sweep ($\forall j\ge 0$).**
$$\texttt{1. [E:.] . \#}^{2j} \xrightarrow{12j + 59\text{ steps}} \text{HALT }(\texttt{O0 = 1RZ}),\qquad \Sigma = j + 5.$$
Same loops shifted by $+2$ cells: prefix (`26` steps, $h\in[-6,3]$ to `G@-3`) $\to$ fill (`4j+6`) $\to$ turn (`4`) $\to$ flip (`4j+6`) $\to$ turn (`8`) $\to$ chunk writer (`4j+8`) lands at `O@(4j+5)` reading `0`. `O0 = 1RZ` (`1` step) writes `1` at `4j+5` and halts with ones $\{-7,-6,4j+5\}\cup\{-1+4i:0\le i<j+2\}$ ($\Sigma=j+5$, total $12j+59$). Setting $2j=N_K$ completes the proof. $\square$

[Verifier](../verification/bb-x-2/eps0p1/verify_bb23.py) (`sh verify.sh`, 8/8 checks, stdlib-only). Coq formalization: pending.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
