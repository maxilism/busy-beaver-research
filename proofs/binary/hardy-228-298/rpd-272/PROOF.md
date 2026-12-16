# Proof of Correctness and Bound: `RPD-272` (`>= 1-Y`, Lean-4 Proved Well-Ordered)

maxilism · CC BY 4.0

## 1. Pinned Upstream Reference, Lean-4 Well-Ordering Status, and Attributions

- **Upstream repository:** [`hzyhhzy/column-ordinal-notations-hzy`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/b146bf1fd9fe8d539f458310723c3d1f81a4443f)
- **Pinned commit SHA:** `b146bf1fd9fe8d539f458310723c3d1f81a4443f` (`2026-12-07T17:18:33Z`)
- **Reference files:** [`notations/RPD/definition.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/notations/RPD/definition.md), [`lean/RPD/src/FiniteDemandRPDFinal.lean`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/lean/RPD/src/FiniteDemandRPDFinal.lean), [`notations/RPD/y-lower-bound/README.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/notations/RPD/y-lower-bound/README.md), and the verbatim bundled kernel [`../ref/rpd.py`](../ref/rpd.py)
- **Exact certification status (strictly separated):**
  - *Lean-4 theorem (machine-checked in host Lean `4.33.1`, 36-module closure, axioms $`\subseteq \{\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}\}`$):* `OrdinalFormal.RPDFiniteDemand.standard_with_top_strictWellOrder` proves that the standard `RPD` domain together with `TOP` is strictly well-ordered (and expansion is well-founded), with no external assumptions on reflection or seed accessibility.
  - *Paper metatheoretic and strength claims (not Lean-formalized inside weak `KP_ω` per `lean/README.md`):* [`proofs/paper/well-ordering.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/b146bf1fd9fe8d539f458310723c3d1f81a4443f/proofs/paper/well-ordering.md) proves `RPD` well-ordering within $`\mathrm{KP}_\omega + \exists\text{ uncountable ordinal}`$ (full set induction). The paper lower bound $`\alpha_{\text{1-Y}} \le \alpha_{\mathrm{RPD}}`$ is documented in [`notations/RPD/y-lower-bound/`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/b146bf1fd9fe8d539f458310723c3d1f81a4443f/notations/RPD/y-lower-bound) and the upstream README comparison chain (not in `proofs/paper/well-ordering.md`, and not end-to-end Lean-certified).
- **Credits:** `hzyhhzy` (`RPD` specification, Python kernel, Lean 4 formalization, and `1-Y` lower-bound notes), `@Phyrion` (original 1-Y well-ordering proof), `@test_alpha0` (reduction to $`\mathrm{KP}_\omega + \exists\text{ uncountable ordinal}`$ and inventor of `e0MN`), `GPT6-astra` (deviser of `RPD`, `ARD`, and `ARD2` per the upstream README), and John Tromp (Binary Lambda Calculus format).

## 2. 1-Step Iterative Multi-Layer Matrix Theorem and `P1` Max-Parent Bisimulation (`rpd.textbook.lam`)

In `../ref/rpd.py`, each column $`C_j`$ ($`0 \le j < m`$) is a root-downward-closed set of triples $`(k, p, q)`$ with $`0 \le q \le p < j`$ (layer $`k`$, parent $`p`$, root $`q`$). When `fs(n)` expands a diagram with nonempty last column $`C_x`$ ($`x = m - 1`$), controller $`(K, c, r_{\max}) = \max_{k, q, p} C_x`$, and width $`d = x - c`$:

- For $`b = 0, \dots, n`$, every column $`C_j`$ ($`j < x`$) is copied to $`\mathrm{move}_b(j)`$ with coordinates mapped by $`\mathrm{move}_b(i) = i`$ if $`i < c`$ else $`i + b d`$.
- At each seam $`x + b d`$ ($`0 \le b < n`$), the seam receives all moved edges of $`C_x`$ strictly below $`(K, \mathrm{move}_b(r_{\max}))`$ in `(layer, root)` order, unioned with the moved copy of $`C_c`$ from block $`b + 1`$, then closed downward in the root coordinate.

### Functional Matrix Representation (`P1` Max-Parent Quotient)

Encode a diagram of $`m`$ columns ($`m = 0`$ is `ZERO`) with layers bounded by $`B`$ via the max-parent projection $`P_1(D) = (m, G)`$, where for $`j \in \{1, \dots, m\}`$, $`k \in \{1, \dots, B\}`$, $`r \ge 1`$:

```math
G(k, r, j) = \max\bigl(\{p + 1 : (k - 1, p, r - 1) \in C_{j-1}\} \cup \{0\}\bigr),
```

augmented by the boundary invariants:

```math
G(k, 0, j) = j \quad (\forall k \ge 0,\ j \ge 1), \qquad G(0, r, j) = 0 \quad (\forall r \ge 1,\ j \ge 1).
```

**Exact Scope of the `P1` Max-Parent Quotient:**
`rpd.py` retains full root-closed sets of $`(k, p, q)`$ triples, including dominated edges with smaller parents at the same $`(k, q)`$. For example, on the standard diagram $`d = [][][(0,1,0)][(0,2,1),(0,2,0)]`$, `rpd.py` yields $`d[1] = [][][(0,1,0)][(0,2,0),(0,1,0)]`$, whereas $`P_1(d[1])`$ retains only the maximum parent $`p + 1 = 3`$ at $`(k = 1, r = 1, j = 4)`$ and drops the dominated triple $`(0, 1, 0)`$.

**Theorem (`P1` Bisimulation and 1-Step Factorization on Layer-Contiguous / Standard Diagrams):**
1. *Layer contiguity:* Every standard `RPD` diagram reachable from `TOP` has contiguous active layers $`\{0, \dots, K\}`$ in every nonempty column (zero gaps, proved by induction on seeds $`S_n`$ and seam merges, and verified across `2,295` distinct standard diagrams). Hence both $`K`$ and $`h`$ are computed by the shared bounded scanner `scan lim fn = lim (\x. fn (succ x) (\w. succ x) x) 0`:

```math
K = \mathrm{scan}\ B\ (\lambda k.\ G(k, 1, m)), \qquad h = \mathrm{scan}\ m\ (\lambda r.\ G(K, r, m)).
```

   On non-standard raw diagrams with layer gaps (for example $`d = [][(2,0,0)]`$), `scan B` stops at the first empty layer $`k = 0`$, so exactness is specifically scoped to layer-contiguous (including all standard) `RPD` diagrams. If $`C_{m-1} = \emptyset`$, then $`K = 0`$, $`G(0, r \ge 1, m) = 0 \implies h = 0`$, and by the boundary invariant $`c = G(0, 0, m) = m`$ and $`d = m \dot{-} c = 0`$, making `step` the exact identity.
2. *`P1` congruence (exact bisimulation):* On all layer-contiguous `RPD` diagrams, dropping dominated edges $`(k, p', q)`$ with $`p' < p`$ alongside $`(k, p, q)`$ commutes identically with `is_zero` and every expansion `fs(n)`:
   - Each shift $`\mathrm{move}_b`$ is strictly increasing on parents and roots, so $`p' < p \implies \mathrm{move}_b(p') < \mathrm{move}_b(p)`$ preserves parent dominance in every copied column and seam.
   - Controller selection maximizes $`(k, q, p)`$, so a dominated smaller-parent edge at the same $`(k, q)`$ can never become the controller.
   - Seam trimming ($`k < K`$ or ($`k = K`$ and $`u < \mathrm{move}_b(r_{\max})`$)) depends only on $`(k, u)`$ and never on $`p`$.
   - Root downward closure is preserved identically under $`\max_p`$, so $`P_1(D[n]) = \mathrm{step\_expand}(P_1(D), n)`$ for every $`n \ge 0`$ and every layer-contiguous diagram $`D`$.
3. *1-step composition:* Because $`\mathrm{move}_1 \circ \mathrm{move}_b = \mathrm{move}_{b+1}`$ and each block shift maps $`C_j`$ onto $`C_{j + d}`$ with root downward-closure pullback

```math
r' = (r \dot{-} m) + \min(r, c) = \text{\texttt{m pred r succ (c pred r pred r)}},
```

   the $`n`$-block expansion in `rpd.py` factors under $`P_1`$ into $`n`$ identical applications of `step B` followed by deleting the final column (`pred m2`):
   - For $`j > m`$: $`v = G(k, r', j - d)`$, shifted by $`+d`$ iff $`v \ge c`$ (preserving $`G'(k, 0, j) = j`$ and $`G'(0, r \ge 1, j) = 0`$).
   - For $`j = m`$ (the seam): takes $`\max(G(k, r, c),\, G_{\mathrm{trim}}(k, r, m))`$ where $`G_{\mathrm{trim}}`$ zeros out $`(k, r)`$ when $`k \ge K`$ and ($`k > K`$ or $`r \ge h`$). Church $`\max(a, b) = (b \dot{-} a) + a`$ is written `(s c) pred (...) succ (s c)`.
   - For $`j < m`$: unchanged ($`G(k, r, j)`$).
4. *Seed $`S_{B-1} = \mathrm{TOP}[B - 1]`$:* $`m = 2`$, $`G_{\mathrm{seed}}(k, r, j) = \text{if } k > 0 \text{ then } j \dot{-} r \text{ else (if } r > 0 \text{ then } 0 \text{ else } j)`$, decoding identically to $`S_{B-1} = [][(0,0,0), \dots, (B-1,0,0)] = \mathrm{RPD.seed}(B - 1) \in \mathrm{Standard}`$ (certified in `lean/shared/src/OrdinalFormal/RPD.lean` via `Standard.child .top (B - 1)`).

Verified bit-for-bit under `P1` against `../ref/rpd.py`: `30/30` live multi-step BLC paths inside `verify_rpd.py` (with contiguous-layer assertions on every column), plus `7,364` standard `P1` expand checks and `150` deep multi-step chains traversing `421` dominated-edge states in clean-room red-team testing (`0` mismatches).

## 3. Non-Vacuous Hardy Driver and Diagonalization of `RPD >= 1-Y`

The Hardy driver `f` evaluates:

```math
f(B) = H'_{\mathrm{RPD}}(S_{B-1}, B)
```

starting at $`S_{B-1} = \mathrm{TOP}[B - 1]`$ with initial argument $`q = B`$, where $`H'_{\mathrm{ZERO}}(q) = q`$ and $`H'_{D}(q) = H'_{D[q]}(q + 1)`$. Because `P1` is an exact bisimulation of `(fs, is_zero)` on all standard `RPD` diagrams, every step in the Hardy descent matches `rpd.py` step for step and terminates in host Lean `4.33.1` by `standard_with_top_strictWellOrder`.

Live BLC normalization verifies exact small values:

- $`H'_{\mathrm{RPD}}(S_0, 0) = 2`$, $`H'_{\mathrm{RPD}}(S_0, 1) = 4`$, $`H'_{\mathrm{RPD}}(S_0, 2) = 9`$,
- $`f(1) = H'_{\mathrm{RPD}}(S_0, 1) = H'_{\mathrm{RPD}}(\mathrm{TOP}, 0) = 4`$.

The closed term evaluates:

```math
\mathrm{RPD\_TERM} = f(f(f(1))) = f(f(4)) = H'_{\mathrm{RPD}}(S_{M-1}, M), \qquad M = f(4) = H'_{\mathrm{RPD}}(S_3, 4) \gg 10^{1000}.
```

Because $`f(2)`$ already reaches width `65` in six steps and $`S_3 > S_2 > S_1 > S_0 = \mathrm{RPD}(1,2)`$, we have $`M \gg 10^{1000}`$, and the outer call $`H'_{\mathrm{RPD}}(\mathrm{TOP}[M - 1], M) = H'_{\mathrm{RPD}}(\mathrm{TOP}, M - 1)`$ diagonalizes `RPD`'s fundamental sequence hierarchy (whose order type satisfies $`\alpha_{\mathrm{RPD}} \ge \alpha_{\text{1-Y}}`$ under `hzyhhzy`'s paper comparison).

## 4. Pure-$`\beta`$ Equivalence Chain

Holding $`U = \lambda x.\ x\,x`$ opaque (`eta = False`, with negative non-equivalence controls in `verify_rpd.py`):

- `rpd.textbook.lam` $`=_\beta`$ `rpd.blc` (`947` bits, zero trailing newline, `0`-$`\beta`$ bit-for-bit compilation from `rpd.lam`)
- `rpd.textbook.lam` $`=_\beta`$ `tm_source.blc` (`4,423` bits, zero trailing newline, closed-combinator SLP-inlined form).

## 5. Binary Turing Machine Compilation and Verification (`BB(272)`)

- **Architecture:** `DAG-DFS v5` + `OPS_HYBRID1` (`R = 196` rules, `z = 6`, `fwd = 0`, `dummy = 0`) + `51`-state `Delta_2_EFB v8 c3` evaluator (`eval_sha256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`, `70/70` windows, `74/74` rules).
- **Machine size and static invariants:** **`272` binary states** (`221` writer + `51` evaluator), **`272/272` (`100%`) static reachability** from state `0`, `0` static evaluator-to-writer escape edges, `1RB`-start (`rows[0][0] == [1, "R", 1]`), unique canonical halt transition `(255, 0) = [0, "L", "Z"]` (`0LZ` in 1-line extended TNF `table.tm`, `-1` in flat `table.tbl`), `table_sha256 = 32bf51a877545bcecee6f8ed77873cc4e59828dacc95e0002c3f24663ca9d781`.
- **Literal blank-tape ($`0^\infty`$) verification:**
  - `../sim_full_c99.c` (1-step literal C99, `sim_c99_literal.txt`): `EVAL_ENTRY step=23,155,594,869`, `HANDOFF_D0 step=23,155,810,010`, `state=227 (eval+6)`, `head=-215146`, `215,140` physical bits, `0` mismatches, `0` debris, `RETURN #3 step=23,166,622,237`, `0` escapes.
  - `../sim_block16_c99.c` (exact Block-12 C99, `sim_block12.txt`): bit-for-bit identical handoff and `RETURN #3`, verified through `RETURN #10 step=79,351,853,086`, `0` escapes.
- **$`\Delta_2`$ safety and end-to-end halting certification:**
  - `strict_run_d2` confirms `HALT_0` with `0` unsafe arities on `C_0..C_3` and live `RPD` engine input $`H'_{\mathrm{RPD}}(S_0, 0) = C_2`$ (`18,331` $`\Delta_2`$ steps).
  - Five companion smoke TMs ([`../smoke-halt/`](../smoke-halt/)) confirm end-to-end blank-tape-to-HALT execution through the identical compiler and evaluator (`0` escapes).
- **Standalone verification:** Run `ulimit -v 2097152 && python3 -IB rpd-272/verify_rpd.py` from the package root (refuses `-O`).
