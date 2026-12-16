# Proof of the Sparse ULPrSS Lower Bounds (32 to 39 Instructions)

maxilism · CC BY 4.0

This document proves unconditional halting (or first blanking for `BLBI38_ULPRSS`), exact final tape structure, zero premature blanks for all four blanking variants, and the stated shifted Veblen fast-growing lower bounds for all seven machines in [champions.json](champions.json).

## 1. The 30-Instruction `NO-S1` Core (`CORE_30`)

A finite sequence $`(a_0, \dots, a_{m-1})`$ with $a_0 = 0$ and $a_i \ge 0$ is difference-encoded over $`\{O, C\}`$ as $`w_{\mathrm{core}} = O \prod_{i=1}^{m-1} e(a_i - a_{i-1})`$, where $e(\delta) = C O^{\delta+1}$ for $\delta \ge 0$ and $e(\delta) = C^{-\delta+1} O$ for $\delta < 0$. A valid boundary configuration places a blank sentinel `.` at logical cell `-1`, optional pass counters `#` strictly to the left of `-1`, a word $`w = w_{\mathrm{core}} C^e`$ ($e \ge 0$) at cells $0 \dots |w|-1$, and $n \ge 1$ fuel marks `#` at cells $|w| \dots |w|+n-1$, with head in state `S0` at cell $|w|-1$. Write $k = n + e \ge 1$ and span $`S = |w| + n = |w_{\mathrm{core}}| + k`$.

The 30-instruction core `CORE_30` (8 states: `F, G, LSCAN, M, P, RET, S0, SKP`, 7 symbols: `., #, O, C, @, $, %`) deletes the `S1` state of the standard 34-instruction sparse ULPrSS core by routing `('S0', 'O') -> ('.', 'L', 'M')` directly into `M`. For every boundary $(w, n)$, `CORE_30` never steps left of cell `-1` and executes the unified `NO-S1` turn law:

1. **Singleton halt (`|w_core| = 1`, `seq = [0]`):** `S0` converts all $e$ trailing `C`s to `#`, replaces the unique `O` by `.`, and moves left to cell `-1` in `M`. Then `M/. -> . R P`, `P/. -> % L RET`, `RET/. -> . R P`, and `P/% -> # L S0` leave cell `-1` blank and cells $0 \dots k$ holding `#^{k+1}`, landing in `S0` on cell `-1` (reading `.`) with exact mark count $N = k + 1 = S$.
2. **Zero deletion (`m >= 2`, `a_{m-1} = 0`):** `S0` converts trailing `C`s to `#` and erases the last `O`, leaving `M` on the rightmost `C` of the final block. Every `O` to its left is matched by a `C` in the processed suffix, so `M` reaches cell `-1` with zero unmatched marks in the body, `M/. -> . R P` sweeps right to the erased cell, and `P/. -> % L RET`, `RET/. -> . R P`, `P/% -> # L S0` return to `S0` on $`w_{\mathrm{core}}[:-1]`$ with fuel $k + 1$ and unchanged span $S' = S$.
3. **Uniform expansion (`m >= 2`, `a_{m-1} > 0`):** Because `S0/O` enters `M` directly even when the cell to the left is `O` (the case `p = m - 2`), `M` treats every positive tail identically. Let $`p = \max\{i < m - 1 : a_i < a_{m-1}\}`$ and let $v_{p+1}$ be the start index of vertex $p + 1$ in $`w_{\mathrm{core}}`$. When `M` marks the last `O` of vertex $p$ with `$`, `F` reaches the erased cell with zero unmatched marks, writes `C`, and `G/# -> O L RET` consumes one fuel mark to write `O`, appending `CO` to the period. Thus for EVERY $a_{m-1} > 0$ (both $p < m - 2$ and $p = m - 2$), writing $`A_0 = w_{\mathrm{core}}[:v_{p+1}]`$, $`P = w_{\mathrm{core}}[v_{p+1}:-1]\,CO`$, $`m_{\mathrm{copy}} = \max(k - 2, 0)`$, and letting $`s \ge m_{\mathrm{copy}} + 1`$ be minimal with $P[s \bmod |P|] = O$, the turn produces

   ```math
   w' = A_0 \cdot (P^\infty)[:s + |P|], \qquad n' = 1.
   ```

All 3,069 small inputs (`len <= 5`, `max_v <= 3`, `e in 0..2`, `n in 1..3`) are checked exhaustively by [verify.py](verify.py) with zero left-wall breaches. For `BBI32_ULPRSS`, `BBCLEAN34_ULPRSS`, `BBI34_ULPRSS`, and `BBCLEAN36_ULPRSS`, the distributed physical `bbi_table` mirrors `L <-> R` so that the initial move is canonical `1RB` while logical coordinate `i` sits at physical cell `-i`.

## 2. Span Monotonicity, Termination, and Stack Simulation under `NO-S1`

**Span monotonicity and prefix retention.** Whenever $a_{m-1} > 0$, $`|A_0| + |P| = |w_{\mathrm{core}}| + 1`$ and $s \ge \max(k - 2, 0) + 1$, giving $`|w'| = |A_0| + s + |P| \ge |w_{\mathrm{core}}| + k = S`$ and $S' = |w'| + 1 \ge S + 1$ (with $S' \ge S + 2$ when $k = 1$). When $a_{m-1} = 0$, $S' = S$ and length decreases by $1$. Consequently, every complete prefix of $A_0 P^\infty$ of word length $\le S$ is retained in $w'$, and exact prefix reachability holds: every prefix of the current sequence is eventually visited with non-decreasing span.

**Termination below $`\varphi_{d_0}(0)`$.** All-zero sequences ($d_0 = 0$, i.e., $0^m$) are handled directly by repeated root deletion: each zero-deletion turn removes the rightmost `0` and drops the rank $V = m$ by $1$ (note that `[0, 0]` has rank $2 > \varphi_0(0) = 1$), reaching `[0]` in $m - 1$ turns. For any starting sequence with maximum upward jump $`d_0 = \max_i (a_{i+1} - a_i) \ge 1`$, every turn preserves upward jumps $\le d_0$ and strictly decreases the natural-sum Veblen tree valuation $`V < \varphi_{d_0}(0)`$ (since $`\varphi_{d_0}(0)`$ is additively indecomposable for $d_0 \ge 1$):
- If $a_{m-1} = 0$, deleting a root vertex drops $V$ by $1$.
- If $a_{m-1} > 0$ and $p < m - 2$, the `NO-S1` rule is identical to standard ULPrSS, strictly decreasing $V$ in $`\mathrm{LPrSS}_{d_0}`$.
- If $a_{m-1} > 0$ and $p = m - 2$, set $`\delta = a_{m-1} - a_{m-2} \ge 1`$ and $\Delta = \delta - 1$. For $\delta = 1$, $`P = CO\,CO`$, so $A_0 P^\infty$ produces $`(a_0, \dots, a_{m-2}, a_{m-2}, \dots, a_{m-2})`$, identical to standard ULPrSS. For $\delta \ge 2$, $P = C O^\delta C O$, which replaces the single weight-$`\delta`$ leaf $a_{m-1}$ on $a_{m-2}$ (contributing $\varphi_{\delta-1}(0)$ to $`\mathrm{ord}(a_{m-2})`$) by a finite subtree attached to $a_{m-2}$ formed from a prefix of $`(a_{m-2} + \Delta, a_{m-2} + \Delta, a_{m-2} + 2\Delta, a_{m-2} + 2\Delta, \dots)`$ with an optional truncated final copy whose upward step can lie strictly below $\Delta$ (for example, `[0, 3]` at fuel `4` yields `[0, 2, 2, 3]`, where the final edge $2 \to 3$ has weight $1 < \Delta = 2$). Every edge in that replacement subtree therefore has weight at most $\Delta = \delta - 1 < \delta$, and every new node exceeds $a_{m-2}$, so no other vertex's children change. Because $\varphi_{\delta-1}(0)$ is closed under natural sum $\oplus$ and under $\varphi_\gamma$ for every $\gamma \le \delta - 2$, an upper bound by $\Delta$ suffices to place the replacement subtree strictly below $\varphi_{\delta-1}(0)$, strictly reducing $V$.

Hence every `NO-S1` pass terminates unconditionally at `('S0', '.')` on cell `-1` with pure `#^N` ($`N = S_{\mathrm{out}}`$).

**3-vertex multiplier, 4-vertex blowup, and stack simulation.** For any $m$-vertex sequence $v$ with $a_0 = 0$ and upward jumps $\le r$, setting $R = 2r + 2$ gives $|w(v)| \le 1 + (2r + 2)(m - 1) < Rm$ and $|w(v, 0)| < Rm$ identically.
1. **3-vertex multiplier ($c = 7/6$):** On $`(A_0, h_0 + a, h_0 + 1)`$ ($a \ge 1$, $A_0$ ending at $h_0$) with $u = S - |A_0| \ge 2a + 4$, the parent of $h_0 + 1$ is $h_0$ ($p < m - 2$), so `NO-S1` matches standard ULPrSS verbatim, producing $q = \lfloor u / (2a + 4) \rfloor \ge 1$ copies of $`(h_0 + a, h_0)`$ and yielding $`u_{\mathrm{new}} > \frac{7}{6} u`$ upon returning to $A_0$. Unrolling across $`k = \lfloor (S - |A_0|) / M_B \rfloor \ge 1`$ copies of a pattern $B$ of period length $M_B$ whose final pair triggers the multiplier yields $`S_{\mathrm{new}} - |A_0| > 7 M_B (c^k - 1)`$.
2. **4-vertex blowup and stack simulation under `NO-S1`:** Starting from $[0, r + 1]$ ($r \ge 2$) with sufficient span $S$, `NO-S1` expands to the doubled spine $`Q_0 = (0, r, r, 2r, 2r, \dots, x_0 r, x_0 r)`$ ($2x_0 + 1$ vertices). In each doubled pair $(j r, j r)$, the first copy is an inert left sibling leaf and choosing the **second** equal-height vertex retains the exact spine embedding (every subsequent node of height $> j r$ takes that second copy as its nearest smaller ancestor). Lowering the next $(x_0 + 1)r$ to $2$ triggers a $p = 0 < m - 2$ expansion creating $`X = Q_0 Q_1`$ ($`Q_1 = Q_0 + 1`$, $M = 4x_0 + 2$ vertices). On every stack transition of $`\mathrm{LPrSS}_r`$:
   - Horizontal copy transitions have $p < m - 2$ (or $\delta = 1$ with $P = COCO$) and match standard ULPrSS verbatim, with $M' \le (m + 2) M$ ($m = b^2$).
   - Leaf spine expansions ($p = m - 2$, $\delta \ge 2$) produce $2x$ vertices (two per original spine vertex). Choosing the second equal-height vertex of each doubled pair retains the spine tree-embedding preorder (leaving the first vertex of each pair as a harmless left sibling leaf), giving $M' = M - 1 + 2x < (m + 2) M$ since $m = b^2 = (x + |B| + 2)^2 > 2x$.
   - The 4-vertex root blowup on $(Y, 0, r, r, 2r)$ lowers $2r$ to $1$ ($p < m - 2$, copying $B = [r, r]$ of period length $M_B = 2r + 6 = R + 4$, which satisfies $R < M_B < 3R$ and $7 M_B > 7 R$ for all $r \ge 2$). From $S \ge 400 R^2$ and $|A_0| \le R p \le S/2$, we obtain $S - |A_0| \ge S/2$, hence $`S < 2 M_B (k + 1) < 6 R (k + 1)`$ and $`k = \lfloor (S - |A_0|) / M_B \rfloor \ge 66 R \ge 264`$. Thus $`R < (k + 1) / 66`$ and $`S^3 < 216 R^3 (k + 1)^3 < (216 / 66^2) R (k + 1)^5 < R (k + 1)^5`$. Because $`7((7/6)^k - 1) > (k + 1)^5`$ holds for every $k \ge 264$ (base $`7((7/6)^{264} - 1) > 265^5`$, step $`7/6 > (266/265)^5`$, verified together with $`216 / 66^2 < 1`$ in exact `Fraction` arithmetic by [verify.py](verify.py)), we conclude $`S_{\mathrm{new}} > 7 M_B (c^k - 1) > 7 R (c^k - 1) > R (k + 1)^5 > S^3`$.

   Therefore, whenever $`S \ge \max\{400 R^2,\ 8 R b^2 (M + 4)\}`$ holds upon reaching $[0, r + 1]$ (with $R = 2r + 2$, $M = 4x_0 + 2$, $b = 2x_0 + 3$, $x_0 \ge 3$), the full $`\mathrm{LPrSS}_r`$ stack simulation completes inside the span invariant and produces

   ```math
   N_{\mathrm{out}} = S_{\mathrm{out}} > F_{\varphi_r(0)}(x_0) + 100.
   ```

## 3. Uniform `NO-S1` $[0, d]$ Amplification Theorem ($\forall d \ge 21$)

**Theorem.** *For every $`d \ge 21`$, a `NO-S1` pass starting from $`[0, d]`$ with fuel $`n = 1`$ terminates with*

```math
N_{\mathrm{out}} > F_{\varphi_{d-3}(0)}(d - 3) + 100 = F_{\varphi_\omega(0)}(d - 3) + 100.
```

*Proof.* Set $a = d - 2 \ge 19$, $r = d - 3 = a - 1 \ge 18$, $R = 2r + 2 = 2a$, $b = 2r + 3 = 2a + 1$, $M = 4r + 2 = 4a - 2$, and $c = 7/6$.
1. **Exact Turn $3d$:** From $[0, d]$ ($n = 1$, $S = d + 4$), Turn $1$ reaches $[0, d-1, d-1]$ ($S = d + 6$), Turns $2 \dots d+1$ clear the duplicate to $[0, d-1]$ ($S = 2d + 5$, $|w_{\mathrm{core}}| = d + 2$, $k = d + 3$), Turn $d + 2$ reaches $[0, a, a, 2a, 2a]$ ($S = 2a + 11$), Turns $d + 3 \dots 3d - 1$ clear the final $2a$ to $[0, a, a, 2a]$ ($S = 4a + 11$), and Turn $3d$ produces the exact sequence

   ```math
   [0,\ a,\ a,\ 2a-1,\ 2a-1,\ 3a-2,\ 3a-2,\ 4a-4], \qquad S = 4a + 12.
   ```

   (Verified for all $`d \in \{5 \dots 30, 40, 50\}`$ by [verify.py](verify.py).)
2. **Copy explosion at $3a - 1$:** Lowering $4a - 4$ down to $3a - 1$ takes at least $a - 3$ non-zero turns, reaching $[0, a, a, 2a-1, 2a-1, 3a-2, 3a-2, 3a-1]$ with $S \ge 5a + 9$. Here $`|A_{\mathrm{pre}}| = |[0, a, a, 2a-1, 2a-1, 3a-2, 3a-2]| = 3a + 11`$. Expanding $3a - 1$ ($\delta = 1$, $P = COCO$, length $2$ per copy) appends $q_0 = \lfloor (S - (3a + 11))/2 \rfloor \ge a - 1$ new copies of $3a - 2$, reaching $[0, a, a, 2a-1, 2a-1, (3a-2)^{a+1}]$ with $S \ge 5a + 10$.
3. **Peeling and two-stage multiplier:** Peeling copies $a + 1 \dots 6$ ($a - 4$ copies of $3a - 2$, each taking at least $3a - 2$ non-zero turns to drop to $0$) reaches Copy #5 with $S_0 \ge 5a + 10 + (a - 4)(3a - 2) = 3a^2 - 9a + 18$. Let $A_0 = [0, a, a, 2a-1, 2a-1]$ ($|A_0| = 2a + 8$).
   - **Copy #5 ($B = [3a-2]^4$, $M_B = 2a + 8$):** Because $(3a^2 - 11a + 10) - (a - 1)(2a + 8) = a^2 - 17a + 18 \ge 56 > 0$ for all $a \ge 19$, we have $`k_1 = \lfloor (S_0 - |A_0|) / (2a + 8) \rfloor \ge a - 1 \ge 18`$, yielding $`S_1 > |A_0| + 7(2a + 8)(c^{a-1} - 1)`$.
   - **Copy #4 ($B = [3a-2]^3$, $M_B = 2a + 6$):** We have $`k_2 = \lfloor (S_1 - |A_0|) / (2a + 6) \rfloor > 7(c^{a-1} - 1) - 1 > 5a`$ for all $a \ge 19$ (base $a = 19$: $7(c^{18} - 1) - 1 > 95$, step: $\frac{7}{6} c^{18} > 5$). Therefore

     ```math
     S_2 > 7(2a + 6)(c^{5a} - 1) > 256(a + 2)^4
     ```

     for all $a \ge 19$ (base $a = 19$: $7 \cdot 44(c^{95} - 1) > 256 \cdot 21^4$, step: $c^5 > (22/21)^4$).
4. **Embedding at $[0, a]$:** Since $`256(a + 2)^4 > \max\{400 R^2,\ 8 R b^2 (M + 4)\}`$ for all $a \ge 19$, peeling down to $[0, a]$ ($a = r + 1$) preserves $S \ge S_2$ and launches the $`\mathrm{LPrSS}_r`$ stack simulation at $x_0 = r = d - 3$, proving $`N_{\mathrm{out}} > F_{\varphi_{d-3}(0)}(d - 3) + 100`$. $\blacksquare$

## 4. The 4-Instruction Reflector (`REFLECT_4`) and Concrete Champions

In `BBI36_ULPRSS`, adding `REFLECT_4` (`S0/. -> . L CTR`, `CTR/# -> . R W1`, `W1/. -> O R F`, `LSCAN/. -> . R P`) handles every pass exit `('S0', '.')` on `#^m . #^K` ($K \ge 2$):
- **If $m \ge 1$:** `S0/. -> . L CTR` moves onto the rightmost counter `#`, `CTR/# -> . R W1` erases it and enters `W1` on the sentinel `.`, `W1/. -> O R F` writes the root `O` and sends `F` right across `#^K`. Each of the first $K - 1$ marks `#` is converted to `O` via the exact `F/# -> C L LSCAN`, `LSCAN/. -> . R P` / `LSCAN/O`, `P/C`, `G` reflection cycle, leaving `#^{m-1} .` followed by $`w([0, K - 2])\, \#`$ in `S0` at the last letter of $w([0, K - 2])$. (Checked exhaustively for all $`m \in \{0 \dots 4\}`$, $`K \in \{2 \dots 25\}`$ in [verify.py](verify.py).)
- **If $m = 0$:** `S0/. -> . L CTR` moves to cell `-2` (reading `.`) and halts cleanly on pure `#^K` (`1^K`).

### Concrete Bounds Verified by [verify.py](verify.py)

1. **`BBI32_ULPRSS` (`32` inst, `8x7`, `1RB`) and `BBCLEAN34_ULPRSS` (`34` inst, `9x7`, `1RB`):**
   Adds two boot arms (`SKP/. -> # L F`, `LSCAN/. -> # R F`, mirrored to `1RB`). Boot exits at step `424` and launches `[0, 6, 3, 2, 2, 2]` ($n = 1$, zero left marks) at step `606`. Literal Turn `200` (step `224,973`) reaches $S = 212$ with prefix $[0, 6, 3, 2, 1, 2, 2, 2, 2, 2, 1, 1, 0, 5, 5, 5, 5, 5, 5, 4]$. Unrolling Copies #6, #5, #4, #3 ($|A_0| = 39$, $M_B = 22, 20, 18, 16$) yields $`k_1 = 7, k_2 = 14, k_3 = 59, k_4 > 600`$, giving $`S_4 > 39 + 7 \cdot 16(c^{600} - 1) > \max\{400 R^2, 8 R b^2 (M + 4)\}`$ at $[0, 6]$ ($r = 5$, $x_0 = 10^{10}$). Thus $`N > F_{\varphi_5(0)}(10^{10}) + 100`$.
2. **`BBI34_ULPRSS` (`34` inst, `8x7`, `1RB`) and `BBCLEAN36_ULPRSS` (`36` inst, `9x7`, `1RB`):**
   Adds four boot arms (`SKP/. -> # L LSCAN`, `LSCAN/. -> @ R RET`, `RET/@ -> O R SKP`, `SKP/@ -> O L G`, mirrored to `1RB`), all provably unreachable inside `CORE_30`. Boot exits at step `1,590` and launches `[0, 21, 26, 20, 20]` ($n = 1$, zero left marks) at step `1,818`. Literal Turn `100` (step `148,456`) reaches $S = 143$ with prefix $[0, 21, 26, \dots]$. Peeling back to $[0, 21, 22]$ ($|[0, 21]| = 24$) generates $q = \lfloor (143 - 24)/2 \rfloor = 59$ new copies of $21$ (60 total). Peeling copies $60 \dots 6$ ($S_0 \ge 143 + 54 \cdot 21 = 1277$) and unrolling Copies #5, #4, #3 ($|A_0| = 1$, $M_B = 52, 50, 48$) yields $`k_1 = 24, k_2 = 287, k_3 > 600`$, giving $`S_3 > 1 + 7 \cdot 48(c^{600} - 1) > \max\{400 R^2, 8 R b^2 (M + 4)\}`$ at $[0, 21]$ ($r = 20$, $x_0 = 10^{10}$). Thus $`N > F_{\varphi_{20}(0)}(10^{10}) + 100`$.
3. **`BBI36_ULPRSS` (`36` inst, `10x7`, `1RB`), `BLBI38_ULPRSS` (`38` inst, `10x7`, `1RB`), and `BBCLEAN39_ULPRSS` (`39` inst, `12x7`, `1RB`):**
   Combines `CORE_30 | REFLECT_4` with two boot arms (`SKP/. -> # R W1`, `W1/O -> . R P`, both unreachable after boot). Boot exits at step `998` and launches `[0, 4, 0, 0, 0]` ($n = 1$) with $m = 4$ left counter marks `####` at step `1,299`. Literal Turn `200` (step `313,576`) reaches $S = 214$ with prefix $[0, 3, 3, 6, 6, 6, 6, 6, 6, 6, \dots]$. Unrolling Copies #7, #6, #5 ($|A_0| = 8$, $M_B = 20, 18, 16$) yields $`k_1 = 10, k_2 = 28, k_3 = 582`$, giving $S_3 > 1.029 \times 10^{41} > 7.68 \times 10^{32}$ at $[0, 3]$ ($r = 2$, $x_0 = 10^{10}$), so Pass 1 outputs $`N_1 > F_{\zeta_0}(10^{10}) + 100 \gg 21`$. Four reflections via `REFLECT_4` and the Uniform $[0, d]$ Theorem ($`d_i = N_i - 2 \ge 21`$, $`N_{i+1} > F_{\varphi_\omega(0)}(N_i - 5) + 100`$) give

   ```math
   N_5 > F_{\varphi_\omega(0)}^4\!\left(F_{\zeta_0}(10^{10})\right) + 100.
   ```

## 5. Exhaustive Blank-Writer Audit (`BBCLEAN34`, `BBCLEAN36`, `BLBI38`, `BBCLEAN39`)

Every nonblank-to-blank transition across all four blanking variants is enumerated and verified by [verify.py](verify.py):
- `BBCLEAN34_ULPRSS` and `BBCLEAN36_ULPRSS` add `('S0', '.') -> ('.', 'R', 'W')` and `('W', '#') -> ('.', 'R', 'W')`. Only two transitions write blank over nonblank: `('S0', 'O') -> ('.', 'L', 'M')` (which always leaves $k \ge 1$ fuel `#` marks to the right) and `('W', '#') -> ('.', 'R', 'W')` (which fires solely during final cleanup). Boot steps $1 \dots 606$ (and $1 \dots 1818$) are verified to contain zero blank configurations. At cleanup on `#^N`, `W` erases all $N$ marks in $N + 1$ defined steps and halts immediately at `('W', '.')` with zero extra steps, so `first_blank == halt_steps`.
- `BLBI38_ULPRSS` adds `('CTR', '.') -> ('.', 'R', 'CTR')` and `('W1', '#') -> ('.', 'R', 'CTR')`, and `BBCLEAN39_ULPRSS` adds `('CTR', '.') -> ('.', 'R', 'W0')`, `('W0', '.') -> ('.', 'R', 'W2')`, and `('W2', '#') -> ('.', 'R', 'W2')`. Nonblank-to-blank writers are `('S0', 'O')` ($k \ge 1$ fuel right), `('CTR', '#')` (during reflection, $N_i \ge 1$ right marks remain), `('W1', 'O')` (boot-only, verified nonblank through step `1,299`), and the final wiper (`('W1', '#')` or `('W2', '#')`). From the Pass-5 `S0` exit at cell `-1`, `S0/. -> . L CTR` takes 1 move to enter `CTR` at cell `-2`. In `BLBI38_ULPRSS`, `CTR` steps right over `.` to `#^{N_5}`, then `CTR` and `W1` alternate wiping `#` to `.`, reaching an all-blank tape for the first time at exact move $N_5 + 3$ from the `S0` exit ($N_5 + 2$ moves from `CTR`), in both even and odd $N_5$ parities. In `BBCLEAN39_ULPRSS`, `CTR -> W0 -> W2` steps to cell `0` and `W2` erases `#^{N_5}`, reaching the first all-blank tape at exact move $N_5 + 3$ from the `S0` exit ($N_5 + 2$ defined moves from `CTR`) and halting immediately at undefined `('W2', '.')` with zero additional moves, giving `first_blank == halt_steps`. $\blacksquare$

Original text and proofs by maxilism are licensed under [CC BY 4.0](LICENSE).
