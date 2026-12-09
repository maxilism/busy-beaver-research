# Proof of Correctness and Bound: `SRPD-228` (`> lim(TBMS)`)

maxilism · CC BY 4.0

## 1. Pinned Upstream Reference, Proof Status, and Attributions

- **Upstream repository:** [`hzyhhzy/column-ordinal-notations-hzy`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/b146bf1fd9fe8d539f458310723c3d1f81a4443f)
- **Pinned commit SHA:** `b146bf1fd9fe8d539f458310723c3d1f81a4443f` (`2026-12-07T17:18:33Z`)
- **Reference files:** [`notations/SRPD/definition.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/notations/SRPD/definition.md), [`notations/SRPD/correspondence.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/notations/SRPD/correspondence.md), [`research/srpd-tbms/README.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/research/srpd-tbms/README.md), and the verbatim bundled kernel [`../ref/srpd.py`](../ref/srpd.py)
- **Well-ordering and strength status (exact separation):**
  - *Well-ordering transfer (paper result):* `SRPD` has no separate Lean-4 leaf module in `hzyhhzy`'s repository. Per `notations/SRPD/correspondence.md`, $`\lvert \mathrm{SRPD} \rvert = \lvert \mathrm{RPD}(1,2) \rvert = \lvert \mathrm{ARD}(1,1,3) \rvert = \lvert \mathrm{ARD2}(1,1,3) \rvert = \lvert \mathrm{IPD}(1,2) \rvert = \lvert \mathrm{e0MN}(1,3) \rvert`$. Thus `SRPD` embeds as the 0-layer initial segment of `RPD`, whose standard-with-top well-ordering is Lean-4 formalized in [`lean/RPD/src/FiniteDemandRPDFinal.lean`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/lean/RPD/src/FiniteDemandRPDFinal.lean) (`OrdinalFormal.RPDFiniteDemand.standard_with_top_strictWellOrder`, host Lean `4.33.1`, axioms $`\subseteq \{\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}\}`$). Per `lean/README.md`, the weak-axiom $`\mathrm{KP}_\omega + \exists\text{ uncountable ordinal}`$ upper bound is a paper argument, not a weak-KP derivation inside Lean.
  - *TBMS lower bound (paper transfer, not a Lean theorem):* [`research/srpd-tbms/README.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/research/srpd-tbms/README.md) records the paper comparison bound:

```math
\mathrm{TBMS\ Limit} \le \mathrm{SRPD}(1,2,4,8,4,1,2,9,38,4,12,42,44) < \mathrm{SRPD}(1,2,4,8,4,2) < S[5] = [][1][2,2][3,3,3][4,4,4,4]
```

    where $`S = [[0]]`$ and $`S[5]`$ has fixed-prefix local counts `1, 2, 4, 8, 16`.
- **Credits:** `hzyhhzy` (`SRPD` packaging, Python kernel, `RPD` Lean 4 formalization, and `SRPD`-TBMS comparison archive), `@Phyrion` (original 1-Y well-ordering proof), `@test_alpha0` (reduction to $`\mathrm{KP}_\omega + \exists\text{ uncountable ordinal}`$ and inventor of `e0MN`), `GPT6-astra` (deviser of `RPD`, `ARD`, and `ARD2` per the upstream README), and John Tromp (Binary Lambda Calculus format).

## 2. 1-Step Functional-Matrix Theorem (`srpd.textbook.lam`)

In `../ref/srpd.py`, a finite graph $`G = [C_1, \dots, C_{m-1}]`$ has an implicit empty root column $`C_0 = []`$ ($`m \ge 1`$ total columns, with $`m = 0`$ halting). When `expand(G, n)` acts on a graph with nonempty last column $`C_{m-1}`$ of height $`h = \lvert C_{m-1} \rvert`$, bad parent $`p = C_{m-1}[h - 1]`$, and span $`d = (m - 1) - p`$, each of the $`n`$ iterations performs three steps:

1. It shifts parents in each bad-part column $`C_k`$ ($`p + 1 \le k \le m - 1`$) via $`q \mapsto q + d`$ if $`q \ge p`$ else $`q`$, and inserts $`d`$ copies of entry $`p`$ at index $`p`$:

```math
\mathrm{move}(L) = \mathrm{moved}[:p] + [\mathrm{moved}[p]]^d + \mathrm{moved}[p:].
```

2. It replaces $`C_{m-1}`$ with $`C_{m-1}[:-1] + C_p[h - 1:]`$ and appends the $`d`$ moved columns.
3. After $`n`$ iterations, it deletes the final column (`result[:-1]`).

### 1-Indexed Matrix Encoding with the $`G(j, 0) = j`$ Invariant

Represent a visible graph $`[C_1, \dots, C_{m-1}]`$ by a Church pair $`(m, G)`$ with $`m \ge 1`$ (and $`m = 0`$ halting):

- Columns $`j \in \{1, \dots, m\}`$: $`j = 1`$ represents $`C_0 = []`$, and $`j \in \{2, \dots, m\}`$ represent $`C_{j-1}`$.
- Rows $`r \ge 1`$: $`G(j, r) = C_{j-1}[r - 1] + 1`$ if $`r \le \lvert C_{j-1} \rvert`$, else $`0`$.
- **Boundary invariant:** $`G(j, 0) = j`$ for every column $`j \ge 1`$.

**Theorem (Branchless 1-Step Equivalence to `srpd.expand`):**
In `srpd.textbook.lam`, `step` computes $`h = \max\{r \in \{0, \dots, m\} : G(m, r) > 0\}`$ via the bounded fold `m (\h. g m (succ h) (\w. succ h) h) 0`, then sets $`c = G(m, h)`$ and $`d = m \dot{-} c`$.

1. **Successor case ($`C_{m-1} = []`$):** $`h = 0`$, so by the boundary invariant $`c = G(m, 0) = m`$ and $`d = 0`$. Then $`m + d = m`$, the $`j > m`$ branch is never taken for $`j \le m`$, and at $`j = m`$, $`r \ge h = 0`$ selects $`G(c, r) = G(m, r)`$. Hence `step` is the exact identity on $`(m, G)`$, eliminating the empty-column conditional. After $`n`$ iterations of `step`, `pred` drops $`m \mapsto m - 1`$, matching `srpd.expand(G, n) == G[:-1]`.
2. **Limit case ($`C_{m-1} \ne []`$):** $`h = \lvert C_{m-1} \rvert \ge 1`$, $`c = p + 1 \in \{1, \dots, m - 1\}`$, and $`d = m - c = (m - 1) - p \ge 1`$.
   - For $`j < m`$: unchanged ($`G'(j, r) = G(j, r)`$).
   - For $`j = m`$: rows $`r < h`$ keep $`G(m, r)`$ (including $`r = 0`$, preserving $`G'(m, 0) = m`$), and rows $`r \ge h`$ read $`G(c, r)`$, matching `column[:-1] + source[len(column) - 1:]`.
   - For $`j > m`$: let $`r' = (r \dot{-} m) + \min(r, c)`$, implemented branchlessly as `m pred r succ (c pred r pred r)` using $`b \dot{-} a = a\ \mathrm{pred}\ b`$:

```math
r' = \begin{cases} 0 & r = 0, \\ r & 1 \le r \le c, \\ c & c \le r \le m, \\ r - d & r > m. \end{cases}
```

     This is the exact 1-indexed pullback of `moved[:p] + moved[p:p+1] * span + moved[p:]` (indices $`1 \dots c - 1`$ map to $`1 \dots c - 1`$, the $`d`$ duplicated entries at $`c \dots m - 1`$ plus the original entry shifted to $`m`$ all map to $`c`$, and indices $`> m`$ shift down by $`d`$).
   - Letting $`v = G(j - d, r')`$, the value shift `v pred c (\y. v) (d succ v)` yields $`v`$ if $`v < c`$ and $`v + d`$ if $`v \ge c`$ (including $`v = 0 < c \implies 0`$, and at $`r = 0`$, $`v = G(j - d, 0) = j - d \ge c + 1 > c \implies v + d = j`$, preserving the boundary invariant $`G'(j, 0) = j`$).
3. **Seed `INITIAL = [[0]]`:** $`m = 2`$, $`G_{\mathrm{init}}(j, r) = r\ \mathrm{pred}\ j = j \dot{-} r`$, giving $`G_{\mathrm{init}}(j, 0) = j`$, $`G_{\mathrm{init}}(1, r \ge 1) = 0`$ ($`C_0 = []`$), $`G_{\mathrm{init}}(2, 1) = 1`$ ($`0 + 1`$), and $`G_{\mathrm{init}}(2, r \ge 2) = 0`$.

Verified bit-for-bit against `../ref/srpd.py` across `97/97` live BLC expand cases covering `29` distinct graphs inside `verify_srpd.py` (and `6,649` standard and raw fuzz checks plus `150` deep multi-step chains in clean-room red-team testing, zero mismatches).

## 3. Non-Vacuous Hardy Driver and Bound Above `lim(TBMS)`

Because $`j = 1`$ explicitly stores the root column $`C_0 = []`$, the Hardy loop `H` performs one extra successor decrement $`m = 1 \to 0`$ (which increments $`n \mapsto n + 1`$), computing:

```math
h(n) = H''_{S}(n) = H'_{S}(n) + 1
```

where $`H'_{G}(n)`$ is the standard Hardy hierarchy on `SRPD` (`H'_[] (n) = n`, `H'_G (n) = H'_{expand(G, n)}(n + 1)`). Live BLC normalization verifies exact small values:

- $`h(0) = 2`$ ($`S \xrightarrow{0} [] \xrightarrow{1} \mathrm{halt}`$ at $`n = 2`$),
- $`h(1) = 4`$ ($`S \xrightarrow{1} [[]] \xrightarrow{2} [] \xrightarrow{3} \mathrm{halt}`$ at $`n = 4`$),
- $`h(2) = 9`$ (matching `counts(S[2]) = [1, 3]` plus root steps).

The closed driver term evaluates:

```math
\mathrm{SRPD\_TERM} = h(h(h(1))) = h(h(4)) = H'_{S[M]}(M + 1) + 1, \qquad M = h(4) = H'_{S[4]}(5) + 1.
```

Since $`S[4] = [][1][2,2][3,3,3]`$ already grows past width `79` on $`h(3)`$ within five steps, $`M = H'_{S[4]}(5) + 1 \gg 10^{1000} \gg 5`$. Therefore the outer call expands $`S[M] > S[5] > \mathrm{SRPD}(1,2,4,8,4,2) > \mathrm{TBMS\ Limit}`$ at argument $`M + 1`$, surpassing `lim(TBMS)` and the `SRPD` fast-growing hierarchy at all indices $`\le H'_{S[4]}(5)`$.

## 4. Pure-$`\beta`$ Equivalence Chain

Holding $`U = \lambda x.\ x\,x`$ opaque (substituted by a free variable before NbE normalization, with `eta = False` enforced and verified via negative non-equivalence controls in `verify_srpd.py`):

- `srpd.textbook.lam` $`=_\beta`$ `srpd.blc` (`653` bits, zero trailing newline, `0`-$`\beta`$ bit-for-bit compilation from `srpd.lam`)
- `srpd.textbook.lam` $`=_\beta`$ `tm_source.blc` (`3,124` bits, zero trailing newline, closed-combinator SLP-inlined form whose depth-invariant `{A, E, N, H}` token subtrees compress tightly under `DAG-DFS v5`).

## 5. Binary Turing Machine Compilation and Verification (`BB(228)`)

- **Architecture:** `DAG-DFS v5` + `OPS_HYBRID1` (`R = 154` rules, `z = 5`, `fwd = 1`, `dummy = 1`) feeding the `51`-state `Delta_2_EFB v8 c3` evaluator (`eval_sha256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`, verified across `70/70` local windows and `74/74` rules).
- **Machine size and static invariants:** **`228` binary states** (`177` writer + `51` evaluator), **`228/228` (`100%`) static reachability** from state `0`, `0` static evaluator-to-writer escape edges, `1RB`-start (`rows[0][0] == [1, "R", 1]`), unique canonical halt transition `(211, 0) = [0, "L", "Z"]` (`0LZ` in 1-line extended TNF `table.tm`, `-1` in flat `table.tbl`), `table_sha256 = eb69b0784928d9d35765584750cf594fbc8f442a145d3f523fc34ac0268bfca8`.
- **Literal blank-tape ($`0^\infty`$) verification:**
  - `../sim_full_c99.c` (1-step literal C99, `sim_c99_literal.txt`): `EVAL_ENTRY step=11,750,576,804`, `HANDOFF_D0 step=11,750,576,805`, `state=183 (eval+6)`, `head=7`, `153,244` physical bits, `0` mismatches, `0` debris, `RETURN #10 step=11,765,377,503`, `0` escapes.
  - `../sim_block16_c99.c` (exact Block-12 C99, `sim_block12.txt`): bit-for-bit identical handoff and `RETURN #10`, verified through `RETURN #20 step=11,808,381,665`, `0` escapes.
- **$`\Delta_2`$ safety and end-to-end halting certification:**
  - `strict_run_d2` confirms `HALT_0` with `0` unsafe arities on `C_0..C_3` and live `SRPD` engine input $`H''_S(0) = C_2`$ (`13,577` $`\Delta_2`$ steps).
  - Five companion smoke TMs built by the exact same `DAG-DFS v5` + `Delta_2_EFB v8 c3` compiler ([`../smoke-halt/`](../smoke-halt/)) boot from $`0^\infty`$ and halt cleanly at `Z` (`11,664,869` to `14,067,508,463` steps, `0` escapes).
- **Standalone verification:** Run `ulimit -v 2097152 && python3 -IB srpd-228/verify_srpd.py` from the package root (refuses `-O`).
