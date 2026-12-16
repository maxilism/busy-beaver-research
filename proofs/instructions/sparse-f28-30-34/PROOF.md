# Proof of Lower Bounds and Zero Premature Blanks for the F28 Family

maxilism · CC BY 4.0

## 1. The F28 Core and Forest Encoding

Using the original symbol labels `0 = Z` (blank/delimiter), `1 = O` (open vertex), `2 = X` (spare / shadow `O`), `3 = C` (close vertex), and `4 = $` (left sentinel), the 28-instruction core `F28` extends hzyhhzy's 26-transition four-symbol `FOREST` macro table with two instructions:

1. `(K, 0) -> (3, L, K)` restarts a completed forest width `M` into the chain `S_{M+2} = (0, 1, ..., M + 1)` of initial width `H = M + 2`.
2. `(S, 4) -> (4, R, K)` reflects the left scan `S` off the sentinel `4` exactly as `(S, 0) -> (0, R, K)` reflects `S` off blank `0`.

The slot `(B, 4)` is left undefined in `F28`, so the core halts immediately when a forest round completes directly adjacent to `4`.

### Lemma 1 (Restart Entry)
For every integer $M \ge 0$, starting `F28` in state `K` at cell `0` on the tape `4` (at `-2`), `3` (at `-1`), `0` (at `0`), and `2^M` (at `1..M`) reaches state `S` at cell `M - 1` after `5(M + 1)` steps with tape `4` (at `-2`), `2^{M+1}` (at `-1..M-1`), `0` (at `M`), and `2` (at `M+1`), without altering cell `-2` or stepping left of `-1`.

*Proof.* At step 1, `(K, 0) -> (3, L, K)` writes `3` at `0` and moves left to `-1` (reading `3`). The loop `K/3 -> 2 R A` followed by `A/3 -> 1 R A` and `A/2 -> 3 L R` converts the `M + 1` cells `-1..M-1` into shadowed open vertices `2^{M+1}`, places delimiter `0` at `M` and spare `2` at `M + 1`, and enters `S` at `M - 1`. This is the exact `FOREST` tape encoding of `S_{M+2}` at initial width `H = M + 2` with base offset `-1`. The script [verify.py](verify.py) checks this identity directly for $`M \in \{0, \dots, 6\}`$. The same trace applies when additional `0` cells separate `4` and `3`, shifted right by the gap size.

### Lemma 2 (Round Simulation and Terminal Exit)
Every `FOREST` descent starting from `S_{M+2}` ($M \ge 0$) maintains a forest of at least two vertices until reaching `[0, 0]`, because every non-root step (`d >= 1`) produces a prefix containing at least `UB` (and for `[0, 1]` with `H - L >= 1` appends at least one copy of `[0]`, giving length at least 2). Therefore the final root deletion always passes through `[0, 0]` (either unfused with `passed = 0`, or fused with `passed = 2`).

When the sentinel `4` sits at cell `offset - 1` (adjacent) or `offset - 2` (gapped), `F28` executes every single round identically to the mathematical map `advance(a, H)` of hzyhhzy's `FOREST` specification, never moves left of `offset - 1`, and leaves `tape[offset - 1]` unchanged. On the terminal `[0, 0]` step with final width `H_final`, `F28` arrives in state `B` at cell `offset - 1` with tape `4` (at sentinel), `0` (at `offset`), and `2^{H_final}` (at `offset + 1 .. offset + H_final`):

1. If `sent_pos == offset - 2` (gapped), cell `offset - 1` holds `0`, so `(B, 0) -> (3, R, K)` writes `3` at `offset - 1` and enters `K` at `offset` on `0`, launching the next round `S_{H_final + 2}` with `sent_pos` now adjacent to the new offset.
2. If `sent_pos == offset - 1` (adjacent), cell `offset - 1` holds `4`, so `F28` reaches `(B, 4)` with tape `4 0 2^{H_final}`.

[verify.py](verify.py) confirms this directly across all 6,484 small-forest test cases (length at least 2, both adjacent and gapped sentinels, arbitrary shadow bits, and both `passed = 0` and `passed = 2` on `[0, 0]`).

## 2. Blank-Tape Launch and the `S_6` Width Bound (`M_2`)

* `BBI30_F28` adds `B0/0 -> 4 R B1`, `B1/0 -> 0 R B` (30 instructions total). At step 3 it reaches `4 0 3 [K:0]` (`M = 0`, gapped). Round 1 (`S_2`) ends at step 34 on `4 3 [K:0] 2^4` (`M_1 = 4`, adjacent), launching Round 2 (`S_6`, initial width `H = 6`).
* `BBI31_F28` adds `B0/0 -> 4 R B1`, `B1/0 -> 0 R B2`, `B2/0 -> 0 R B` (31 instructions total). At step 4 it reaches `4 0 0 3 [K:0]`. Round 1 (`S_2`) ends at step 35 on `4 0 3 [K:0] 2^4` (`M_1 = 4`, gapped), launching Round 2 (`S_6`, gapped). After Round 2 finishes with width `M_2`, `(B, 0) -> (3, R, K)` launches Round 3 (`S_{M_2 + 2}`, adjacent), which terminates at `(B, 4)` with width `M_3`.

Literal blank-tape replay in [verify.py](verify.py) verifies the first 200 rounds of `S_6` (`80,366` steps for `BBI30_F28`, `80,367` steps for `BBI31_F28`), reaching width `H = 166` and a forest of 83 vertices with leftmost tree `t_0 = [0, 1, 2, 3, 4, 3, 3, 2]` (8 vertices) followed by ten trees of size at least 4 rooted at positions

```math
p \in \{63, 58, 50, 40, 36, 29, 24, 20, 14, 8\}.
```

Because the four-vertex width formula $W_p(h) = 2p - 30 + \lceil 30 (5/4)^{\lfloor(h - 2p)/6\rfloor} \rceil$ is monotone in $h$ and gives a lower bound on actual tape width (for instance, at $p = 0, h = 8$ we have $W_0(8) = 8$, while the first turn on `[0, 1, 2, 3]` already reaches width `10`), chaining this lower bound from right to left gives:

1. $p = 63, h = 166 \implies W_{63}(166) = 211$.
2. $p = 58, h = 211 \implies W_{58}(211) = 939$.
3. $p = 50, h = 939 \implies W_{50}(939) = 886{,}365{,}947{,}307{,}501$.
4. $p = 40$: $k = \lfloor (h - 80)/6 \rfloor = 147{,}727{,}657{,}884{,}570 > 11(10^{10} + 4)$. Since $(5/4)^{11} > 10$, $`W_{40}(h) > 10^4 T_3`$.
5. For each of the remaining six stages ($p \le 36 \le 71$), $h \ge 10^4 T_i$ implies $\lfloor (h - 2p)/6 \rfloor \ge 11(T_i + 4)$, hence $`W_p(h) > 10^4 T_{i+1}`$.

Thus when the computation returns to the prefix `t_0`, the tape width exceeds $10^4 T_9$. Since `t_0` is not a star tree, $`\Phi(t_0) = t_0`$ with $m = |t_0| = 8$, and $t_0 = W(P)$ where $P = [0, 1, 2, 3, 2, 2, 1]$ is a normal forest of Cantor normal form value

```math
\alpha = \omega^{\omega^{\omega+2} + 1} > \omega^{\omega^\omega} = \theta_3.
```

Because $`10^4 T_9 > \max\{2048,\ 32((T_9 + 1) + 2)(8 + 4)\}`$, applying the Simulation Lemma of `FOREST` with source parameter $x = T_9 + 1$ yields the strict bound

```math
M_2 \ge H_{W(P)}(T_9 + 1) = F_{\alpha}(T_9 + 1) > F_{\alpha}(T_9) > f_{\omega^{\omega^\omega}}(10 \uparrow\uparrow 9).
```

Here crossing from the shifted hierarchy $F_\beta$ to Wainer's $f_\beta$ uses the upstream `FOREST` CNF fundamental-sequence convention (for which $`F_\beta(x) \ge f_\beta(x)`$ for every $\beta \le \varepsilon_0$ and $x \ge 1$). This establishes the bounds for `BBI30_F28`, `NUMI31_F28`, and `BLBI32_F28`.

## 3. The Restart Lemma for `S_{M_2 + 2}` (`M_3`)

Let $d = M_2 + 2$. Clearly $d > 1000$. Round 3 of `BBI31_F28` begins at $S_d = (0, 1, \dots, d - 1)$ with initial width $H = d$ ($L = d - 1$, $H - L = 1$).

### Lemma 3 (Step-Down and Amplification of $S_d$)
For every integer $d \ge 1000$, the width-bounded `FOREST` descent from $(S_d, d)$ finishes with final width $`W > F_{\varepsilon_0}(d - 3)`$.

*Proof.*
1. Step 1 of `advance(S_d, d)` has $b = 1$, $H - L = 1$, and produces $S_{d-1} \cdot (d - 2)$ with $H = d + 2$ ($L = d$, so $H - L = 2$).
2. By downward induction on $`e \in \{d - 2, \dots, 2\}`$, suppose the descent reaches $S_{d-1} \cdot e$ with width $H_e$ satisfying $`H_e - L_e \ge 2`$ and $H_e \ge d + 2 + 2(d - 2 - e)$, where $L_e = 2d - 2 - e$. The parent of $e$ in $S_{d-1}$ is $e - 1$, so the copied block begins with $(e - 1, e)$, whose first two `O` offsets relative to $L_e$ are $1$ and $2$. Since $`H_e - L_e \ge 2`$, the next forest contains the prefix $S_{d-1} \cdot (e - 1) \cdot e$ and increases the width by at least $1$. Returning to the prefix $S_{d-1} \cdot (e - 1)$ requires deleting the trailing vertex of depth $e \ge 2$, which is a non-root step and increases the width by at least $1$ more. Hence $`H_{e-1} \ge H_e + 2`$ while $`L_{e-1} = L_e + 1`$, preserving $`H_{e-1} - L_{e-1} \ge 3 > 2`$.
3. At $e = 1$, the descent reaches $S_{d-1} \cdot 1$ with $L_1 = 2d - 3$ and $H_1 \ge d + 2 + 2(d - 3) = 3d - 4$, so $`H_1 - L_1 \ge d - 1 \ge 4`$. The parent of $1$ is the root $0$, and the first four vertices of $S_{d-1}$ are $(0, 1, 2, 3)$ with `O` offsets $`1, 2, 3, 4 \le H_1 - L_1`$. Thus the next step retains the prefix $S_{d-1} \cdot (0, 1, 2, 3)$, appending a four-vertex tree to $Q = S_{d-1}$ ($p = d - 1$).
4. The available width for this four-vertex tree is $z = H_1 - 2(d - 1) \ge d - 2$. By the Four-Vertex Tree Width Lemma of `FOREST`, when the computation returns to $Q = S_{d-1}$, the width satisfies

   ```math
   H' \ge 2(d - 1) + 6(5/4)^{\lfloor (d - 2)/6 \rfloor}.
   ```

   Direct exact rational verification in [verify.py](verify.py) confirms $6(5/4)^{\lfloor (d - 2)/6 \rfloor} > 32 d(d + 3)$ for $1000 \le d \le 1011$, and incrementing $d$ by $6$ multiplies the left side by $5/4$ and the right side by at most $(1006/1000)^2 < 5/4$. Therefore $`H' > \max\{2048,\ 32((d - 2) + 2)((d - 1) + 4)\}`$.
5. Since $S_{d-1}$ is a non-star tree of $m = d - 1$ vertices, $`\Phi(S_{d-1}) = S_{d-1}`$. Applying the Simulation Lemma with source parameter $x = d - 2$ yields the strict bound

   ```math
   W \ge H_{S_{d-1}}(d - 2) = F_{\theta_{d-3}}(d - 2) > F_{\theta_{d-3}}(d - 3) = F_{\varepsilon_0}(d - 3).
   ```

Substituting $d = M_2 + 2$ yields $`M_3 > F_{\varepsilon_0}(M_2 - 1)`$, proving the bounds for `BBI31_F28`, `NUMI32_F28`, `BLBI33_F28`, and `BBCLEAN34_F28`. In particular, `BBI31_F28` improves on the published lower bound at 35 instructions. By monotonicity $`\mathrm{BB}_i(31) \le \mathrm{BB}_i(35)`$, so this comparison concerns proven lower bounds.

## 4. Pure Consecutive Ones and Exhaustive Blank-Writer Audit

1. **Consecutive ones (`NUMI31_F28`, `NUMI32_F28`).** The five tables `BBI30_F28`, `BLBI32_F28`, `BBI31_F28`, `BLBI33_F28`, and `BBCLEAN34_F28` start with `1RB` (mapping sentinel `4` to physical `1` and spare `2` to physical `3`), while `NUMI31_F28` and `NUMI32_F28` start with `3RB`. Adding `(B, 4) -> (0, R, HALT)` erases the sentinel `4` at cell `0` and halts immediately on cell `1` (which holds `0`) with symbolic tape `2^{M_k}` ($`k \in \{2, 3\}`$). Swapping physical symbols `1 <-> 3` maps original symbol `2` to literal `1` and sentinel `4` to physical `3` (producing the `3RB` initial instruction) while keeping blank `0` fixed, so the halting tape is pure contiguous `1^{M_k}` with zero other nonblank cells.
2. **Zero premature blanks (`BLBI32_F28`, `BLBI33_F28`, `BBCLEAN34_F28`).** Step 1 writes the sentinel `4` at cell `0` and leaves `B0`, which has zero incoming transitions in the entire table. Across every transition in `F28`, the only defined rule reading `4` is `(S, 4) -> (4, R, K)`, which preserves `4` at cell `0`. By Lemma 2, the head never reaches cell `0` in any state other than `S` until the terminal `(B, 4)` transition fires at the end of the final round with tape `4 0 2^{M_k}`. Therefore `tape[0] == 4` at every single step from step 1 up to `(B, 4)`, making any premature blank tape impossible.
3. **Final wipe:**
   * In `BLBI32_F28` and `BLBI33_F28`, `(B, 4) -> (0, R, S)` erases `4` while `2^{M_k}` remains nonblank on cells `2..M_k+1`, `(S, 0) -> (0, R, K)` crosses the `0` at cell `1`, and `(K, 2) -> (0, R, K)` (unused in `F28`) erases `2^{M_k}` left to right. The tape becomes blank for the first time on the $`M_k`$-th erasure (`first_blank > M_k`).
   * In `BBCLEAN34_F28`, `(B, 4) -> (0, R, W1)`, `(W1, 0) -> (0, R, W2)`, and `(W2, 2) -> (0, R, W2)` perform the same left-to-right wipe and then hit undefined `(W2, 0)`, halting immediately on the exact blank tape (`first_blank == halt_steps > M_3`).

Original text and proofs by maxilism are licensed under [CC BY 4.0](LICENSE). Upstream attribution and terms are retained.
