# BB(22, 2): `W16_BB22_V1Z_P4`

maxilism · 6 December 2026

From blank tape (`A@0` on $0^\infty$), the 22-state binary Turing machine `W16_BB22_V1Z_P4` halts at `Q1 = 1RZ` with
$$\Sigma(\texttt{W16\_BB22\_V1Z\_P4}) = M_2 + 2 > f_{\varepsilon_0}\!\left(f_{\omega \uparrow\uparrow 17}(2) - 4\right) > f_{\varepsilon_0}^2(16),$$
exceeding the previous 22-state bound ($> f_{\varepsilon_0}(f_{\omega^3}(f_{\omega^2+\omega+1}(2)))$, one $f_{\varepsilon_0}$ pass on a depth-4 seed). It leaves the exact same terminal tape as the `pass=2` twin `W15_BB22_V1Z` in strictly more steps.

**Tables.** Primary (`W16_BB22_V1Z_P4`, `0RB`-TNF, 44/44 active slots, halt `Q1 = 1RZ`):

```text
0RB1RJ_0RC1LR_0RD1RG_0RE0RS_1LF0LN_0RG1RD_0LP0RH_1RI0RI_1LA1RH_0LL0LK_0LE1LJ_1LM0LM_1LN1LL_1RO1LE_1LF1RC_0LQ0LP_1RA1RZ_1LB0LB_1RT0RT_1LU1RS_0LM1RV_0LH1RU
```

`1RB`-TNF mirror twin (`W16_BB22_V1Z_P4_1RB`, identical $\Sigma$, $-4$ steps, halt `O1 = 1RZ`):

```text
1RB0RK_0LC1LQ_0RN0LD_1LE0LE_1RF1LD_0LP1LG_0RI0RH_0RA1RG_1RJ0RJ_1RK1RI_1LL1RA_1RB1LM_0LQ1LC_0RO0RN_1LF1LZ_0LM1RR_0LA0LS_1RP0RP_1LT0LT_1RU1LS_0RJ1LV_0RD1LU
```

Prior `pass=2` twin (`W15_BB22_V1Z`, identical `A..R`; differs only in `S..V`):

```text
0RB1RJ_0RC1LR_0RD1RG_0RE0RS_1LF0LN_0RG1RD_0LP0RH_1RI0RI_1LA1RH_0LL0LK_0LE1LJ_1LM0LM_1LN1LL_1RO1LE_1LF1RC_0LQ0LP_1RA1RZ_1LB0LB_1RT0RV_1RU1RS_0LM0RI_1LU1RS
```

**Macro encoding.** Aligned 2-bit blocks $[2b,2b+1]$ encode `00='.'`, `01='0'`, `10='#'`, `11='1'`. Macro ports (`state:entry_bit`, shared by `W16_BB22_V1Z_P4` and `W15_BB22_V1Z`):

| Macro | `B` | `E` | `F` | `G` | `M` | `P` | `R` | `S` |
|---|---|---|---|---|---|---|---|---|
| Port (`0RB`) | `M:1` | `E:1` | `S:0` | `C:0` | `U:0` | `H:0` | `B:1` | `J:1` |

All 28 non-halt rules of `bb21-o-core` replay bit-for-bit on both machines (`G(#)` exits to the 2-state `V1Z` reloader/halt controller). Relative to `W15_BB22_V1Z`, `W16_BB22_V1Z_P4` adds $+2$ binary steps on `F(.)` (`4` vs `2`) and $+2$ on `M(#)` (`7` vs `5`), with equal step counts on the other 26 rules. Write $L\ [E:.]\ R$ for state `E` at cell `1` of blank block `0` (`[0,1]=00`) with strings $L$ on blocks $<0$ and $R$ on blocks $>0$, and $F(w,f)$ for the final fuel $N$ in $[E:.]\ .\#^N$ from $[E:.]\ w.\#^f$.

**Stage-0 boot ($t=0\dots 73{,}903$).** From `A@0`, `W16_BB22_V1Z_P4` runs `A->B->C->D->E` (`t=4`), `#. [E:.] #` (`t=28`), `0 [E:.] 111000` (`t=115`, `W15`: `109`), `0 [E:.] . #^{18}` (`t=2{,}669`, `W15`: `2{,}625`), and reaches `'' [E:.] w_{20} . ##` at `t=73{,}903` (`W15`: `73{,}585`, $\Delta=+318$; `1RB` twin: `73{,}899`), where
$$w_{20} := 1^{20}(01)^{10}0(010)^{19}$$
is a balanced depth-20 Dyck word (`len=98`, fuel `2`, `149` ones, blank left tape), bit-for-bit identical (head-relative) to `W15_BB22_V1Z` at `t=73{,}585`.

**Stage 1.** Since $w_{20}$ contains $1^{20}0^{20}$ as a sub-Hydra, `bb21-o-core` reduces `'' [E:.] w_{20} . ##` with $\min h = 0$ to `'' [E:.] . #^{M_1}`, where
$$M_1 = F(w_{20},2) > F(1^{20}0^{20},2) > f_{\omega \uparrow\uparrow 17}(2) > f_{\varepsilon_0}(16).$$

**Stage-2 reload ($\forall N\ge 0$).**
$$\texttt{'' [E:.] . \#}^N \xrightarrow{24\text{ steps},\ h\in[-4,3]} \texttt{\#. [E:.] \#}^{N+1}.$$
Because `#^N` starts at cell `4` and is never read, this holds identically for all $N\ge 0$ on both machines.

**Stage-2 expansion ($\forall N\ge 2$).**
$$\texttt{\#. [E:.] \#}^{N+1} \xrightarrow{\min h = 0} \texttt{\#. [E:.] } 1^N 0^N\texttt{ . \#}.$$
By induction on $m=0\dots N-1$ via the local peel-back lemma `a [E:c] 1^m 0^m #^{r+1} . # -> [E:a] 1^{m+1} 0^{m+1} #^r . #` ($a\in\{.,0,\#\}, c\in\{0,\#\}$, $\min h=-1$; 126 binary instances and full runs $N=2\dots 10$ verified with $\min h=0$), leaving `#.` at $[-4,-3]$ untouched. Reducing `#. [E:.] 1^{M_1}0^{M_1} . #` exits at `#. [E:.] . #^{M_2}` with
$$M_2 = F(1^{M_1}0^{M_1},1) > f_{\omega \uparrow\uparrow (M_1-3)}(2) > f_{\varepsilon_0}(M_1-4) > f_{\varepsilon_0}\!\left(f_{\omega \uparrow\uparrow 17}(2)-4\right) > f_{\varepsilon_0}^2(16).$$

**Final halt ($\forall M\ge 0$).**
$$\texttt{\#. [E:.] . \#}^M \xrightarrow{20\text{ steps},\ h\in[-4,3]} \text{HALT }(\texttt{Q1 = 1RZ}),\qquad \Sigma = M+2.$$
Cell `4` is never read, preserving the $M$ ones in `#^M` plus `2` ones in $[-4,3]$. End-to-end Stage-2 runs from `'' [E:.] . #^N` halt at `(84, Σ=4)` (`N=1`), `(344 vs 332, Σ=8)` (`N=2`), and `(10474 vs 10390, Σ=32)` (`N=3`).

**Step dominance over `W15_BB22_V1Z`.** Identical post-boot tapes, identical macro transition sequence across Stages 1–2 ($\Delta\ge 0$ on all 28 rules, $+2$ on `F(.)` and `M(#)`), identical 24-step reload, and identical 20-step halt give equal $\Sigma = M_2+2$ and
$$S(\texttt{W16\_BB22\_V1Z\_P4}) - S(\texttt{W15\_BB22\_V1Z}) = 318 + 2\left(\#_{F(.)}^{\text{Stg 1,2}} + \#_{M(\#)}^{\text{Stg 1,2}}\right) > f_{\varepsilon_0}^2(16). \quad \square$$

[Verifier](../verification/bb-x-2/v1z-p4/verify_bb22_stretch.py) (`sh verify.sh`, 8/8 checks, stdlib-only). Coq formalization: pending.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
