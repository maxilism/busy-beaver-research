# Proof of Correctness and Bound: `ARD2-298` (`> ARD > RPD >= 1-Y`, Lean-4 Proved Well-Ordered)

maxilism · CC BY 4.0

## 1. Pinned Upstream Reference, Lean-4 Well-Ordering Status, and Attributions

- **Upstream repository:** [`hzyhhzy/column-ordinal-notations-hzy`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/b146bf1fd9fe8d539f458310723c3d1f81a4443f)
- **Pinned commit SHA:** `b146bf1fd9fe8d539f458310723c3d1f81a4443f` (`2026-12-07T17:18:33Z`)
- **Reference files:** [`notations/ARD2/definition.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/notations/ARD2/definition.md), [`lean/ARD2/src/ARD2SkylineFinal.lean`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/lean/ARD2/src/ARD2SkylineFinal.lean), [`proofs/paper/ard-le-ard2-13.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/proofs/paper/ard-le-ard2-13.md), [`proofs/paper/rpd-le-ard-a2.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/proofs/paper/rpd-le-ard-a2.md), and the verbatim bundled kernel [`../ref/ard2.py`](../ref/ard2.py)
- **Exact certification status (strictly separated):**
  - *Lean-4 theorem (machine-checked in host Lean `4.33.1`, 57-module closure, axioms $`\subseteq \{\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}\}`$):* `OrdinalFormal.ARD2Skyline.standard_with_top_strictWellOrder` proves that the skyline `ARD2` standard domain with `TOP` is strictly well-ordered (and expansion is well-founded on all legal graphs), with no external assumptions on reflection or seed accessibility.
  - *Paper metatheoretic and strength claims (not Lean-formalized inside weak `KP_ω` per `lean/README.md`):* [`proofs/paper/ard2-well-ordering.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/proofs/paper/ard2-well-ordering.md) proves `ARD2` well-ordering in $`\mathrm{KP}_\omega + \exists\text{ uncountable ordinal}`$ and skyline isomorphism with `ARD2-legacy`. The order-type comparison chain combines [`notations/RPD/y-lower-bound/`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/b146bf1fd9fe8d539f458310723c3d1f81a4443f/notations/RPD/y-lower-bound) ($`\alpha_{\text{1-Y}} \le \alpha_{\mathrm{RPD}}`$), [`proofs/paper/rpd-le-ard-a2.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/proofs/paper/rpd-le-ard-a2.md) ($`\alpha_{\mathrm{RPD}} < \alpha_{\mathrm{ARD}}`$), and [`proofs/paper/ard-le-ard2-13.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/proofs/paper/ard-le-ard2-13.md) ($`\alpha_{\mathrm{ARD}} \le \lvert \mathrm{ARD2}(1,3) \rvert < \alpha_{\mathrm{ARD2}}`$):

```math
\alpha_{\text{1-Y}} \le \alpha_{\mathrm{RPD}} < \alpha_{\mathrm{ARD}} \le \lvert \mathrm{ARD2}(1,3) \rvert < \alpha_{\mathrm{ARD2}},
```

    where $`\mathrm{ARD2}(1,3) = [][(0,0,1)] = A_2[1][1]`$. Per the upstream README, these paper order-type embeddings do not assert indexed fundamental-sequence commutation across distinct notation systems.
- **Credits:** `hzyhhzy` (`ARD2` skyline specification, Python kernel, Lean 4 formalization, and comparison papers), `@Phyrion` (original 1-Y well-ordering proof), `@test_alpha0` (reduction to $`\mathrm{KP}_\omega + \exists\text{ uncountable ordinal}`$ and inventor of `e0MN`), `GPT6-astra` (deviser of `RPD`, `ARD`, and `ARD2` per the upstream README), and John Tromp (Binary Lambda Calculus format).

## 2. 1-Step Iterative Lex-Downward-Closed Matrix Theorem (`ard2.textbook.lam`)

In `../ref/ard2.py`, each column $`C_j`$ ($`0 \le j < m`$) is a skyline of `(row, parent, max_root)` triples $`(k_0, p_0, q_0)`$ with $`0 \le k_0, q_0 \le j`$ and $`0 \le p_0 < j`$, where parents strictly decrease and `(row, max_root)` pairs strictly increase. Both `row = j` and `root = j` act as `SELF` references that move with their child, and `predecessor((k, p, q), child)` lowers a moved controller by decrementing `q` if `q > 0`, borrowing `(k - 1, p, child)` if `q = 0` and `k > 0`, or dropping if `k = q = 0`.

### Lexicographic Downward-Closed Matrix Representation (Exact Bijection)

Encode any legal skyline `ARD2` diagram of $`m`$ columns ($`m = 0`$ is `ZERO`) by a 1-indexed function $`G(j, k, r)`$ ($`1 \le j \le m`$, $`1 \le k, r \le j`$):

```math
G(j, k, r) = \max\bigl(\{p_0 + 1 : (k_0, p_0, q_0) \in C_{j-1},\ (k - 1, r - 1) \le_{\mathrm{lex}} (k_0, q_0)\} \cup \{0\}\bigr).
```

Because a skyline has strictly decreasing parents as `(row, max_root)` strictly increases, $`G(j, \cdot, \cdot)`$ is uniquely determined by $`C_{j-1}`$ and conversely uniquely recovers every triple of the skyline $`C_{j-1}`$ (exact bijection, zero quotient loss).

**Theorem (1-Step Iterative Factorization for Skyline `ARD2`):**
Let $`m \ge 1`$. Compute the active row ceiling and controller of the last column $`C_{m-1}`$ using the shared bounded scanner `scan`:

```math
K = \mathrm{scan}\ m\ (\lambda k.\ G(m, k, 1)).
```

1. **Successor case ($`C_{m-1} = \emptyset`$):** $`K = 0`$, so `K (\w. ...) (cont m g)` leaves $`(m, G)`$ unchanged and `pred m2` deletes the final column, matching `ard2.fs(n) == ARD2(columns[:-1])`.
2. **Limit case ($`C_{m-1} \ne \emptyset`$):** $`K \ge 1`$ is the 1-indexed controller row, $`h = \mathrm{scan}\ m\ (G(m, K))`$ is the 1-indexed controller root, $`c = G(m, K, h) = \mathrm{cut} + 1 \in \{1, \dots, m - 1\}`$, and $`d = m - c = \mathrm{width} \ge 1`$.
   - **Row and root pullback `mv src`:** Given a source column `src` ($`\in \{c, \dots, m - 1\}`$) shifted by $`+d`$ to column $`j = \mathrm{src} + d`$, define the root pullback

```math
r_b = (r \dot{-} m) + \min(r, c) = \text{\texttt{m pred r succ (c pred r pred r)}}
```

     and the row-and-root lookup:

```math
v = \begin{cases} G(\mathrm{src}, k, r_b) & \text{if } k < c, \\ G(\mathrm{src}, c, 1) & \text{if } c \le k < m, \\ G(\mathrm{src}, k - d, r_b) & \text{if } k \ge m. \end{cases}
```

     *Why the middle case reads $`(c, 1)`$:* Every edge $`(k_0, p_0, q_0)`$ in $`C_{\mathrm{src}-1}`$ with $`k_0 \ge \mathrm{cut}`$ moves to $`k_0 + d \ge m - 1`$ (1-indexed $`\ge m`$). Therefore for any intermediate row $`k \in \{c, \dots, m - 1\}`$, $`(k - 1, r - 1) \le_{\mathrm{lex}} (k_0 + d, \mathrm{move}(q_0))`$ holds for every root $`r`$ iff $`k_0 \ge \mathrm{cut}`$, whose maximum parent is identically $`G(\mathrm{src}, c, 1)`$. At $`k = m`$ (the `SELF` row when $`\mathrm{src} = c`$ at the seam), $`k - d = c`$, so `mv c` rebinds both row `SELF` ($`k = m \mapsto c`$) and root `SELF` ($`r = m \mapsto r_b = c`$). Shifting $`v \mapsto v + d`$ iff $`v \ge c`$ gives the exact moved matrix entry.
   - **Borrow-ceiling `predecessor` at the seam ($`j = m`$):** Because $`G(m, k, r)`$ is lexicographically downward-closed, trimming the single maximum lex-point $`(K, h)`$ from $`G(m, \cdot, \cdot)`$:
     - when $`h > 1`$ (`root > 0`), preserves $`(K, h - 1)`$ and removes $`(K, h)`$,
     - when $`h = 1`$ and $`K > 1`$ (`root == 0, row > 0`), removes $`(K, 1)`$ and preserves $`(K - 1, r)`$ for all $`r \in \{1, \dots, m\}`$ (including $`r = m`$, the seam child borrow `(row - 1, parent, child)`),
     - when $`K = h = 1`$, removes $`(1, 1)`$ completely.
     Thus `predecessor` reduces to a single lex-cutoff `k pred K (\z. g m k r) (r pred h (\z. g m k r) 0)`, merged via pointwise $`\max`$ with `mv c`.
   - **New columns ($`j > m`$):** `mv (j - d)`.
   - **Unchanged prefix ($`j < m`$):** $`G(j, k, r)`$.
   - Iterating `step` $`n`$ times and dropping column $`m + n d`$ via `pred m2` reproduces `ARD2.fs(n)` identically.
3. **Seed $`A_n = \mathrm{TOP}[n]`$:** $`m = n`$, $`G_{\mathrm{seed}}(j, k, r) = \text{if } k \le j \land r \le j \text{ then } j - 1 \text{ else } 0`$, matching $`C_0 = \emptyset`$ and $`C_{j-1} = \{(j - 1, j - 2, j - 1)\}`$ for $`2 \le j \le n`$, certified in `lean/ARD2/src/ARD2SkylineDomain.lean` via `Standard.child .top n`.

Verified bit-for-bit against `../ref/ard2.py`: `28/28` live multi-step BLC paths inside `verify_ard2.py`, plus `10,480` standard and raw valid adversarial checks and `150` deep multi-step chains in clean-room red-team testing (`0` mismatches, exact `ARD2` object equality).

## 3. Non-Vacuous Hardy Driver and Diagonalization of `ARD2`

The Hardy driver `f` evaluates:

```math
f(n) = H'_{\mathrm{ARD2}}(A_n, n + 1)
```

where $`A_n = \mathrm{TOP}[n] \in \mathrm{Standard}`$. Every Hardy step preserves `Standard` and strictly descends in `CompareLt`, so termination is proved in host Lean `4.33.1` by `standard_with_top_strictWellOrder`.

Live BLC normalization verifies exact small values:

- $`f(0) = H'_{\mathrm{ARD2}}(A_0, 1) = 1`$,
- $`f(1) = H'_{\mathrm{ARD2}}(A_1, 2) = 3`$ ($`A_1 = [[]] \xrightarrow{2} \mathrm{ZERO}`$ at $`q = 3`$),
- $`H'_{\mathrm{ARD2}}(A_2, 0) = 2`$ ($`A_2 \xrightarrow{0} [[]] \xrightarrow{1} \mathrm{ZERO}`$ at $`q = 2`$).

The closed term evaluates:

```math
\mathrm{ARD2\_TERM} = f(f(2)) = H'_{\mathrm{ARD2}}(\mathrm{TOP}[M], M + 1), \qquad M = f(2) = H'_{\mathrm{ARD2}}(A_2, 3).
```

Here $`A_2 = \mathrm{ARD2}(1, 5)`$ strictly dominates $`A_2[3] > A_2[1] > A_2[1][1] = [][(0,0,1)] = \mathrm{ARD2}(1, 3)`$, and expanding $`H'_{\mathrm{ARD2}}(A_2, 3)`$ already reaches width `111` in six steps, giving $`M = H'_{\mathrm{ARD2}}(A_2, 3) \gg 10^{1000}`$. The outer call $`f(M) = H'_{\mathrm{ARD2}}(\mathrm{TOP}[M], M + 1)`$ diagonalizes `ARD2`'s fundamental sequence hierarchy at index $`M`$, where the order type of `ARD2` satisfies:

```math
\alpha_{\mathrm{ARD2}} > \lvert A_2 \rvert > \lvert \mathrm{ARD2}(1,3) \rvert \ge \alpha_{\mathrm{ARD}} > \alpha_{\mathrm{RPD}} \ge \alpha_{\text{1-Y}}.
```

Because the upstream paper embeddings do not assert indexed fundamental-sequence commutation across distinct notation systems, this statement is phrased strictly in terms of `ARD2`'s own Hardy diagonalization and the proved order-type hierarchy, without asserting an unproved pointwise small-argument Hardy inequality between `ARD2`, `ARD`, `RPD`, and `1-Y`.

## 4. Pure-$`\beta`$ Equivalence Chain

Holding $`U = \lambda x.\ x\,x`$ opaque (`eta = False`, with negative non-equivalence controls in `verify_ard2.py`):

- `ard2.textbook.lam` $`=_\beta`$ `ard2.blc` (`1,183` bits, zero trailing newline, `0`-$`\beta`$ bit-for-bit compilation from `ard2.lam`)
- `ard2.textbook.lam` $`=_\beta`$ `tm_source.blc` (`3,936` bits, zero trailing newline, closed-combinator SLP-inlined form).

## 5. Binary Turing Machine Compilation and Verification (`BB(298)`)

- **Architecture:** `DAG-DFS v5` + `OPS_HYBRID1` (`R = 225` rules, `z = 5`, `fwd = 1`, `dummy = 0`, dead `INC_1` state pruned because `best.slp` has `0` rules with `right == 1`) + `51`-state `Delta_2_EFB v8 c3` evaluator (`eval_sha256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`, `70/70` windows, `74/74` rules).
- **Machine size and static invariants:** **`298` binary states** (`247` writer + `51` evaluator), **`298/298` (`100%`) static reachability** from state `0`, `0` static evaluator-to-writer escape edges, `1RB`-start (`rows[0][0] == [1, "R", 1]`), unique canonical halt transition `(281, 0) = [0, "L", "Z"]` (`0LZ` in 1-line extended TNF `table.tm`, `-1` in flat `table.tbl`), `table_sha256 = 5695ac44ba8ed2b3a68bdca124d80f0a68e74c70f2d29f7aac28da348a2ea786`.
- **Literal blank-tape ($`0^\infty`$) verification:**
  - `../sim_full_c99.c` (1-step literal C99, `sim_c99_literal.txt`): `EVAL_ENTRY step=17,973,647,176`, `HANDOFF_D0 step=17,973,647,177`, `state=253 (eval+6)`, `head=7`, `189,520` physical bits, `0` mismatches, `0` debris, `RETURN #3 step=17,983,031,586`, `0` escapes.
  - `../sim_block16_c99.c` (exact Block-12 C99, `sim_block12.txt`): bit-for-bit identical handoff and `RETURN #3`, verified through `RETURN #10 step=97,480,919,059`, `0` escapes.
- **$`\Delta_2`$ safety and end-to-end halting certification:**
  - `strict_run_d2` confirms `HALT_0` with `0` unsafe arities on `C_0..C_3` and live `ARD2` engine inputs $`f(0) = C_1`$ (`713` steps) and $`f(1) = C_3`$ (`10,760` $`\Delta_2`$ steps).
  - Five companion smoke TMs ([`../smoke-halt/`](../smoke-halt/)) confirm end-to-end blank-tape-to-HALT execution through the identical compiler and evaluator (`0` escapes).
- **Standalone verification:** Run `ulimit -v 2097152 && python3 -IB ard2-298/verify_ard2.py` from the package root (refuses `-O`).
