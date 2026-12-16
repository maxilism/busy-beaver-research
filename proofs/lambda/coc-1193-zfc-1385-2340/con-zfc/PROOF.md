# Sub-1,400-Bit Pure Tromp BLC `Con(ZFC)`: `con-hull0-1385.blc` (`1,385` Bits, `-400b` / `-22.4%`)

*maxilism · CC BY 4.0*

**Acknowledgments:** Direct $`\Delta_0`$-over-`HF` witness extraction and the standalone `Con(ZFC)` shortest-undecidable-term challenge were sparked by John Tromp.

---

## 1. Executive Summary and Verified Release Manifest

Pure closed Tromp Binary Lambda Calculus `Con(ZFC)` drops by **exactly `-400` bits (`-22.4%`)** from the prior `con-zf2-1785.blc` (`1,785` bits) down to **`1,385` bits (`514` AST nodes)** in `con-hull0-1385.blc`, while the **zero-`pow_fn` directly-executable pure proof-search** variant drops by **`-269` bits** (`1,785b -> 1,516b`). All 6 release artifacts pass 100% of the standalone 8-gate zero-trust verification suite (`48 / 48` gates green), with clean multi-line commented Tromp-style single-binder `.lam` listings compiling bit-for-bit (`0` hidden $`\beta`$-steps) to exact `.blc` files whose on-disk byte lengths (`wc -c`) equal their exact bit lengths and whose on-disk `sha256sum` digests match the manifest below.

| Artifact | Bits | Nodes | Delta vs `1,785b` | Architecture and Axiom Schema | Pure-$`\beta`$ Opaque Basis | Zero-Trust 8-Gate | SHA-256 (on-disk `.blc`) |
|---|---:|---:|---:|---|---|---|---|
| [`con-hull0-1385.blc`](con-hull0-1385.blc) ([`.lam`](con-hull0-1385.lam), [`.textbook.lam`](con-hull0-1385.textbook.lam)) | **1,385** | **514** | **-400b (-22.4%)** | **FixedE `pow_fn` CPS Tableau + Dual-`E` `Hull_0` (`G_B2`) + `gn_0=F`** | `[M = \x. x x]` (+ std-`Y` checked) | **8/8 PASS** | `b96b0d770590445f5722be1839c17db196d03c945178dad75a7ddfc6db16ab27` |
| [`con-hull0-1401-yopq.blc`](con-hull0-1401-yopq.blc) ([`.lam`](con-hull0-1401-yopq.lam), [`.textbook.lam`](con-hull0-1401-yopq.textbook.lam)) | **1,401** | **518** | **-384b (-21.5%)** | Same as above, keeping full `Y` combinator intact/opaque | `[Y]` intact | **8/8 PASS** | `454bdbbfe77dc366e434eadd1eda8a46214eca04471d6b1ddc5ebe4bf569f1a6` |
| [`con-zf1-1413.blc`](con-zf1-1413.blc) ([`.lam`](con-zf1-1413.lam), [`.textbook.lam`](con-zf1-1413.textbook.lam)) | **1,413** | **532** | **-372b (-20.8%)** | FixedE `pow_fn` CPS Tableau + Single-Schema `ZF-1` (`gn_0=[0]`) | `[M = \x. x x]` (+ std-`Y` checked) | **8/8 PASS** | `313546281a462512178f24571eba96d915924da23c0c4f7b67380ea46f0da487` |
| [`con-zf1-1429.blc`](con-zf1-1429.blc) ([`.lam`](con-zf1-1429.lam), [`.textbook.lam`](con-zf1-1429.textbook.lam)) | **1,429** | **536** | **-356b (-19.9%)** | FixedE `pow_fn` CPS Tableau + Single-Schema `ZF-1` (`gn_0=[0]`, `Y` intact) | `[Y]` intact | **8/8 PASS** | `4fd0c24db1d16ba1c7b1a967d71fa72549a6af2883165901ebe1cd00154d567b` |
| [`con-hull0-pureproof-1516.blc`](con-hull0-pureproof-1516.blc) ([`.lam`](con-hull0-pureproof-1516.lam), [`.textbook.lam`](con-hull0-pureproof-1516.textbook.lam)) | **1,516** | **551** | **-269b (-15.1%)** | **Zero-`pow_fn` Directly-Runnable Pure Tableau (`eqN`) + Dual-`E` `Hull_0` + `gn_0=F`** | `[M = \x. x x]` (+ std-`Y` checked) | **8/8 PASS (0-patch)** | `e113db832dcc3ef5aef881d939298bba08f9c67aa2aefeacb82791573645c9a3` |
| [`con-hull0-pureproof-1526-yopq.blc`](con-hull0-pureproof-1526-yopq.blc) ([`.lam`](con-hull0-pureproof-1526-yopq.lam), [`.textbook.lam`](con-hull0-pureproof-1526-yopq.textbook.lam)) | **1,526** | **547** | **-259b (-14.5%)** | Same as above, keeping full `Y` combinator intact/opaque (zero `pow_fn`) | `[Y]` intact | **8/8 PASS (0-patch)** | `b67fbe47d7ce3b6a4cc4516b4df5a342dcd1fe0d84719687b1daacd95d0ae0a6` |

**Comparison against prior BLC baselines:**
- Prior `con-zf2-1785.blc` (`1,785` bits, `591` nodes): reduced by `-400` bits (`-22.4%`) at `1,385b`, by `-384b` `[Y]`-opaque (`1,401b`), and by `-269b` without `pow_fn` (`1,516b`).
- Prior `Ext`-inclusive `con-zfc-2012.blc` (`2,012` bits): reduced by `-627` bits (`-31.2%`).

---

## 2. Exact Bit-Cost Dissection: `con-zf2-1785.blc` vs `con-hull0-1385.blc`

Component breakdown measured on `con-zf2-1785.blc` (`2,407b` raw $`\to`$ `1,785b` opt) vs direct AST measurement of `con-hull0-1385.blc` (`1,877b` textbook $`\to`$ `1,385b` opt):

| Component | `con-zf2-1785.blc` (NK + `ZF-2`) | `con-hull0-1385.blc` (FixedE + `Hull_0`) | Delta | Mechanism |
|---|---:|---:|---:|---|
| Variable shifting (`mV` + `lift`) | `281b` (`238b + 43b`) | **`0b`** | **-281b** | Final-Tagless HOAS (`All (\v. ...)`, `push e v`) eliminates de Bruijn shifting and capture-avoiding substitution. |
| Formula / Nat equality (`eq`) | `100b` | **`0b`** | **-100b** | Fixed-Relation `pow_fn` enumerates $`E : [\mathrm{tr}, \mathrm{Ng}\,\mathrm{tr}]^{M \times M}`$, so `E u z` **is** the `In` CPS transformer (`0` bits for `In` + `0` bits for `eq`). |
| Proof rules (`ImpI`, `AlI`, `MP+AlE`, `DN`, `gt`, `xblk`) | `~570b` (`96+76+183+35+180`) | **`~375b`** (`All 100 + Nand 120 + step 155`) | **-195b** | Cut-free single-connective `{Nand, All}` CPS tableau needs zero context `G`, zero `MP`, zero `ImpI`/`DN`. |
| Finite-relation enumerator (`pow + [tr, Ng tr]`) | `0b` | **`~150b`** | `+150b` | Replaces `eq` + literal-list `pq` threading (`~150b` in `PureProof` $`\to`$ `1,516b` vs `1,385b`, net `-131b`). |
| Set-theory schema (`Sep'+GC` vs `Hull_0`) | `~375b` (`Sep' 139 + GC 236`) | **`~425b`** (incl. `Im+pu+hb`, **0** `xblk` helpers) | **-130b** (net w/ `xblk`) | Single equality-free schema `Hull_0` (`G_B2`) + dual membership `E u z := z ∈ u` (eliminates `\t. E t u` $`\to`$ `E u`) + shared `BI`/`hb`. |
| Formula / var generators (`gf_next + gn_next + fl_next`) | `220b` (`167 + 53`) | **`242b`** (`181 + 61`) | `+22b` | Direct HOAS `gf_next` + `Q` (`35b`), with `gn_0 = F` (`6b`, saving `-10b` over `[0]`). |
| `Y` / `M`, init args, outer loop wiring | `~239b` | **`~193b`** (`init 40 + Q 35 + loop 118`) | **-46b** | `M = \x. x x` inlined into `a a` + `o o`, `gn_0 = F`, pure-$`\beta`$ beam search and curried-redex sorting. |
| **TOTAL (closed BLC)** | **`1,785b` (`591n`)** | **`1,385b` (`514n`)** | **-400b (-22.4%)** | **Verified pure-$`\beta`$ (`eta=False`), 0 hidden steps.** |

---

## 3. Architecture and Lever Shootout Table

Every candidate architecture was implemented, compiled to closed BLC, optimized, and measured directly:

| Disposition | Architecture / Lever | Measured BLC | Delta vs `1,785b` | Key Takeaway |
|---|---|---:|---:|---|
| **Adopted (flagship)** | **FixedE `pow_fn` CPS Tableau + Dual-`E` `Hull_0` (`G_B2`) + `gn_0=F` (`M`-opaque)** | **`1,385b`** (`514n`) | **-400b** | Eliminates `mV`, `lift`, `eq`, `pq`, `G`, `Sub`, `(\t. E t u)`. Passes 8/8 gates. |
| **Adopted (companion)** | Same as above, **`[Y_DB]`-opaque** (`con-hull0-1401-yopq`) | **`1,401b`** (`518n`) | **-384b** | Identical architecture with full `Y` combinator intact (`+16b` over `M`-inlined). |
| **Adopted (companion)** | **FixedE `pow_fn` CPS Tableau + Single-Schema `ZF-1`** (`con-zf1-1413` / `1429`) | **`1,413b`** / `1,429b` | **-372b** / -356b | Pure-`∈` single-schema `ZF-1` beats `ZF-2` by `-102b`. Superseded by `Hull_0` + dual-`E` + `gn_0=F` by `-28b`. |
| **Adopted (companion)** | **Zero-`pow_fn` Directly-Runnable `PureProof` (`eqN` + Dual-`E` `Hull_0` + `gn_0=F`)** | **`1,516b`** (`551n`) | **-269b** | Beats `1,785b` by `-269b` with zero `pow_fn` tower (`1,526b` `[Y]`-opaque). Runs stages `D=0..2` and positive controls with 0 patching. |
| **Adopted (lever)** | **Dual-membership `E u z := z ∈ u`** (`Sub p u = BI p (E u) ...`) | **-14b** (`1415 -> 1401b`) | n/a | Eliminates `(\t. E t u)` lambda inside `Sub` because `pow` enumerates all $`2^{M^2}`$ relations symmetrically. |
| **Adopted (lever)** | **Empty initial variable list `gn_0 = F` (`\c.\a. a`)** | **-12b** (`1398 -> 1386b`) | n/a | Shifts `gf` by 1 stage (`|gf_0..3| = 0,0,1,6`). `gn_D` still has `D` binders vs max index `D-2`, keeping `e0` unreachable. |
| **Adopted (lever)** | **Pure-$`\beta`$ optimizer (curried-alias dedup + redex permutation + beam search)** | **-30b to -45b** vs baseline optimizer | n/a | Verified `1,785b -> 1,785b` on `con-zf2-1785.blc` (confirming `-400b` is architectural). Beam search cut `1,527b -> 1,516b` (`-11b`) on `PureProof` and `1,386b -> 1,385b` on `Hull_0`. |
| **Superseded** | FixedE `pow_fn` CPS Tableau + `ZF-2` (`Sep' + GC`) | `1,515b` | -270b | Strictly `+102b` heavier than `ZF-1` (`1,413b`) and `+130b` heavier than `Hull_0` (`1,385b`). |
| **Superseded** | Equality-free Theory `K` (`K_0`) in FixedE | `1,462b` (`1,463b` Y) | -323b | Sound and equiconsistent in pure `∈`, but `ok (e F)` + `Ng (E x w)` costs `+47b` over `Hull_0` (`G_B2`). |
| **Superseded** | `ZF-1U` (`u ∈ a` + `0 ∈ 1` base atom) in FixedE | `1,489b` | -296b | `0 ∈ 1` base setup costs more than removing `let Sub` saves (`+76b` vs `1,413b`). |
| **Superseded** | Zero-inner-`Y` `it`-continuation (`step = \nxt.\al.\it. al it nxt al it`) on `Hull_0` | `1,425b` (`1,438b` Y) | -360b | Eliminates inner `Y` loop, but threading 4th arg `it` through `All/Nand/tr/fail/it0` costs `+24b` more than `o o`. |
| **Rejected** | Direct Layered Finite-Model Search (`LayeredModel`, no tableau) | `1,875b` | **+90b** | `mkdom` + `walk` + layer-stack fold heavier than CPS tableau (`+490b` worse than `1,385b`). |
| **Rejected** | Natural Deduction (`con-zf2-1785` NK engine) + `ZF-1` | `1,991b` | **+206b** | De Bruijn `swap01` inside `ZF-1` requires a second `mV` call (`+206b` worse than `1,785b`). |
| **Rejected** | De Bruijn 4-Constructor `ev`-Tableau (`{In, Nd, Al, Mp}`) | `2,112b` | **+327b** | Pays both data constructors and recursive `Y` evaluator (`+727b` worse than `1,385b`). |
| **Rejected** | Zero-Context Hilbert (`Imp + Bot + All`, `ZF-2`) | `2,213b` | **+428b** | `K/S/Al-dist/Al-vac` + 3 nested `gf` loops cost `+428b` over `NK` and `+828b` over `1,385b`. |
| **Rejected** | Skolemized `NBG_min` (`pow_fn` finite partial-model search, 13 constants) | `3,341b` | **+1,556b** | 13 Skolem constants + 10 axioms dominated by pure-`∈` `Hull_0` (`+1,956b` worse). |

---

## 4. Complete Mathematical Soundness and Completeness Proofs

### 4.1 Theorem 1: `Con(Hull_0) <=> Con(ZFC)` (Pure `{∈}`, Zero Primitive `=`, Zero Base Axioms)

Work in pure first-order logic with a single binary relation symbol $`E`$ and **no equality symbol**. Interpret $`E(u, z)`$ as dual membership $`z \in u`$ (trivially isomorphic to standard $`\in`$ via $`z \in u :\equiv E(u, z)`$). Define $`p \subseteq u :\equiv \forall t.\, (t \in p \to t \in u)`$.

For every pure-$`\in`$ formula $`\phi(v, p, \vec{q})`$ (writing $`\psi :\equiv \neg\phi`$ for readability, which likewise ranges over all pure-$`\in`$ formulas), the single axiom schema $`\mathrm{Hull}_0(\phi)`$ is the universal closure:

```math
\mathrm{Hull}_0(\phi) \;:\equiv\; \forall \vec{q}.\; \forall d.\; \exists w.\; \Big(\underbrace{\big((\forall v \in w.\, \phi(v, d, \vec{q})) \to \forall v.\, \phi(v, d, \vec{q})\big)}_{\mathrm{hb}_\phi(w, d)} \;\land\; \forall u \in w.\; \big((\neg\forall p.\, \phi(u, p, \vec{q})) \;\land\; \forall p.\, (p \subseteq u \to \mathrm{hb}_\phi(w, p))\big)\Big).
```

Equivalently, in terms of $`\psi(v, p, \vec{q}) \equiv \neg\phi(v, p, \vec{q})`$:
- $`\mathrm{hb}_\phi(w, p) \;\equiv\; (\exists v.\, \psi(v, p, \vec{q})) \to \exists v \in w.\, \psi(v, p, \vec{q})`$,
- $`\neg\forall p.\, \phi(u, p, \vec{q}) \;\equiv\; \exists p.\, \psi(u, p, \vec{q})`$.

#### Proof of Direction 1 (`Con(ZFC) => Con(Hull_0)`: Soundness in `ZFC`)

Let $`V \models \mathrm{ZFC}`$, fix any formula $`\psi(v, p, \vec{q})`$ and parameters $`d, \vec{q} \in V`$. For any $`p \in V`$, define via Scott's trick:

```math
S(p) \;=\; \begin{cases} \{v \in V_{\alpha(p)+1} : \psi(v, p, \vec{q})\} & \text{if } \exists v.\, \psi(v, p, \vec{q}), \text{ where } \alpha(p) = \min\{\operatorname{rank}(v) : \psi(v, p, \vec{q})\}, \\ \emptyset & \text{otherwise.} \end{cases}
```

Each $`S(p)`$ is a set by Separation on $`V_{\alpha(p)+1}`$, and is nonempty iff $`\exists v.\, \psi(v, p, \vec{q})`$. By $`\omega`$-recursion (Replacement, Power Set, and Union):

```math
C_0 = S(d), \qquad D_n = \bigcup_{u \in C_n} \mathcal{P}(u), \qquad C_{n+1} = C_n \cup \bigcup_{p \in D_n} S(p), \qquad w = \bigcup_{n < \omega} C_n.
```

Then $`w`$ is a set in $`V`$ satisfying all three clauses of $`\mathrm{Hull}_0`$:
1. **Seed (`hb(w, d)`):** If $`\exists v.\, \psi(v, d, \vec{q})`$, then $`\emptyset \neq S(d) = C_0 \subseteq w`$, so $`\exists v \in w.\, \psi(v, d, \vec{q})`$.
2. **Support ($`\forall u \in w.\, \exists p.\, \psi(u, p, \vec{q})`$):** Every $`u \in w`$ enters via $`S(d)`$ or $`S(p)`$ for some $`p \in D_n`$, so $`\psi(u, p, \vec{q})`$ holds for that $`p`$.
3. **Subset Closure ($`\forall u \in w.\, \forall p \subseteq u.\, \mathrm{hb}(w, p)`$):** If $`u \in w`$ and $`p \subseteq u`$, choose $`n < \omega`$ with $`u \in C_n`$. Then $`p \in \mathcal{P}(u) \subseteq D_n`$, so if $`\exists v.\, \psi(v, p, \vec{q})`$, then $`\emptyset \neq S(p) \subseteq C_{n+1} \subseteq w`$.

Note that in `con-hull0-1385.textbook.lam`, $`d = e\,F`$ is also allowed to occur among $`\vec{q}`$ as parameter $`q_0`$. This is a specialization of $`\forall \vec{q}\,\forall d`$, hence 100% sound in $`\mathrm{ZFC}`$, while arbitrary schemas with $`d`$ absent from $`\vec{q}`$ appear whenever $`\phi`$ skips index $`2`$. Thus $`\mathrm{ZFC} \vdash \mathrm{Hull}_0(\phi)`$ for every instance. $`\square`$

#### Proof of Direction 2 (`Con(Hull_0) => Con(ZFC)`: Completeness / Interpretation)

Let $`M = (D, \in)`$ be any model of $`\mathrm{Hull}_0`$ in pure first-order logic without equality.

- **Lemma 1 (Container Congruence `=_L`):** Define $`x =_L y :\equiv \forall c.\, (x \in c \leftrightarrow y \in c)`$. Clearly $`=_L`$ is an equivalence relation on $`D`$ preserving the left argument of $`\in`$. To prove full Leibniz congruence (for every pure-$`\in`$ formula $`\theta(v, \vec{r})`$), suppose $`x =_L y`$ and $`\theta(x, \vec{r})`$. Instantiate $`\mathrm{Hull}_0`$ with $`\psi(v, p) :\equiv \theta(v, \vec{r}) \land (v =_L x)`$ and arbitrary $`d \in D`$. Since $`v = x`$ witnesses $`\psi(x, d)`$, $`\mathrm{hb}(w, d)`$ yields $`v_0 \in w`$ with $`\theta(v_0, \vec{r}) \land (v_0 =_L x)`$. By left-slot substitution, $`v_0 \in w \implies x \in w \implies y \in w`$. By the support clause at $`u = y \in w`$, $`\exists p.\, \psi(y, p)`$, hence $`\theta(y, \vec{r})`$.
  Therefore $`=_L`$ is a congruence for $`\in`$, and the quotient structure $`\overline{M} = M/(=_L)`$ is a model of **first-order logic with genuine equality `=`** satisfying **$`\mathrm{Hull}_0`$ for all $`\{\in, =\}`$-formulas** (every $`\{\in, =\}`$-formula $`\varphi`$ translates equivalently to a pure-$`\in`$ formula $`\tilde{\varphi}`$ replacing `=` with `=_L`).

  *(Independent machine-checked cross-check: $`\overline{M}`$ models `CGB2Ax.hullRaw` + FOL with equality from `google-deepmind/cryptids`, `Cryptids/Semantics/Zf173/CGB2Core.lean` and `ZFToCGB2Final.lean`, verified in Lean 4 to be equiconsistent with `ZF`. Below is the complete self-contained proof directly inside $`\overline{M}`$.)*

- **Lemma 2 (Self-Contained Derivation of Extensionality-Free `ZF⁻` on `S`-Sets in $`\overline{M}`$):** Work inside $`\overline{M}`$ (with genuine equality `=` and $`\mathrm{Hull}_0`$ for all $`\{\in, =\}`$-formulas, **without Extensionality**, so empty sets and singletons need not be unique):
  1. **Empty set $`e_0`$:** $`\psi(v, p) \equiv \bot`$ gives a $`w`$ with $`\forall u \in w.\, \bot`$, so $`\forall u.\, u \notin w`$. Fix one such empty set $`e_0`$.
  2. **Singletons $`\mathrm{Sing}(s, x)`$:** Define $`\mathrm{Sing}(s, x) :\equiv \forall z.\, (z \in s \leftrightarrow z = x)`$. For any $`x`$, $`\psi(v, p) \equiv (v = x)`$ gives $`w`$ with $`x \in w`$ (by $`\mathrm{hb}(w, d)`$) and $`\forall u \in w.\, u = x`$ (by Support), so $`\exists s.\, \mathrm{Sing}(s, x)`$. Even without Extensionality, every singleton uniquely determines its element ($`\mathrm{Sing}(s, x) \land \mathrm{Sing}(s, y) \implies x \in s \implies x = y`$) and is nonempty ($`x \in s`$, so $`s \neq e_0`$).
  3. **Unordered Pairs $`\{a, b\}`$:** If $`a = b`$, take any singleton of $`a`$. Otherwise $`a \neq b`$, so at least one of $`a, b`$ differs from $`e_0`$. **WLOG $`a \neq e_0`$** (note that even if $`a`$ is another empty set, $`e_0 \subseteq a`$ still holds vacuously). Take $`d = a`$ and $`\psi(v, p) \equiv (p = a \land v = a) \lor (p = e_0 \land v = b)`$. Since $`a \neq e_0`$, $`\mathrm{hb}(w, a)`$ puts $`a \in w`$. Since $`e_0 \subseteq a \in w`$, $`\mathrm{hb}(w, e_0)`$ puts $`b \in w`$. By Support, every $`u \in w`$ is $`a`$ or $`b`$.
  4. **Transitive Hull $`\mathrm{tc}(x)`$ (`nd_transHull`):** Take $`d = e_0`$ and $`\psi(v, p) \equiv (p = e_0 \land v = x) \lor \mathrm{Sing}(p, v)`$. Since $`e_0`$ is empty, $`\neg\mathrm{Sing}(e_0, v)`$ for all $`v`$, so $`\mathrm{hb}(w, e_0)`$ puts $`x \in w`$. For every $`t \in w`$ and $`v \in t`$, pick any $`s`$ with $`\mathrm{Sing}(s, v)`$. Then $`s \subseteq t`$, $`s \neq e_0`$, and $`v`$ is the unique element satisfying $`\mathrm{Sing}(s, \cdot)`$, so $`\mathrm{hb}(w, s)`$ puts $`v \in w`$. Thus $`x \in w`$ and $`\forall t \in w.\, t \subseteq w`$.
  5. **Non-singleton transitive superset $`U(A)`$:** Fix any singleton $`s_0`$ with $`\mathrm{Sing}(s_0, e_0)`$ (so $`e_0 \neq s_0`$), form unordered pairs $`p_1 = \{A, e_0\}`$, $`p_2 = \{e_0, s_0\}`$, $`p_3 = \{p_1, p_2\}`$, and let $`U(A) = \mathrm{tc}(p_3)`$. Then $`A \in U(A)`$ and $`A \subseteq U(A)`$, $`e_0, s_0 \in U(A)`$ (so $`U(A)`$ has $`\ge 2`$ distinct elements and $`\neg\exists z.\, \mathrm{Sing}(U(A), z)`$), and $`U(A)`$ is transitive.
  6. **Singleton-tagged `S`-membership:** Define $`x \in_S y :\equiv \exists s.\, (\mathrm{Sing}(s, x) \land s \in y)`$. By singleton element-uniqueness and the fact that a non-singleton $`U`$ never satisfies $`\mathrm{Sing}(U, z)`$:
     - **`S`-Separation $`\{z \in_S A : \theta(z)\}`$:** Let $`U = U(A)`$ (non-singleton, transitive, $`A \subseteq U`$). Apply $`\mathrm{Hull}_0`$ with $`d = e_0`$ and $`\psi(v, p) \equiv (p = e_0 \land v = U) \lor (\exists z.\, v \in A \land \mathrm{Sing}(v, z) \land \theta(z) \land \mathrm{Sing}(p, v))`$. Since $`\neg\mathrm{Sing}(e_0, v)`$, $`\mathrm{hb}(w, e_0)`$ puts $`U \in w`$. For every $`z \in_S A`$ with $`\theta(z)`$, pick $`s_z \in A`$ with $`\mathrm{Sing}(s_z, z)`$ and $`p`$ with $`\mathrm{Sing}(p, s_z)`$. Then $`s_z \in A \subseteq U`$, so $`p \subseteq U \in w`$ and $`p \neq e_0`$, hence $`\mathrm{hb}(w, p)`$ forces $`s_z \in w`$ ($`z \in_S w`$). Conversely, by Support, every raw element $`u \in w`$ is either $`U`$ (not a singleton) or an element $`u \in A`$ with $`\mathrm{Sing}(u, z) \land \theta(z)`$. Thus $`z \in_S w \iff z \in_S A \land \theta(z)`$, **and every raw element of $`w`$ lies in $`\{U\} \cup A`$**.
     - **`S`-Collection, `S`-Union, and `S`-Pairing:** For `S`-Pairing, choose $`s_a, s_b`$ with $`\mathrm{Sing}(s_a, a), \mathrm{Sing}(s_b, b)`$ and take $`\{s_a, s_b\}`$. For `S`-Collection of $`R(z, y)`$ on $`A`$, take $`U = U(A)`$, $`d = e_0`$, and $`\psi(v, p) \equiv (p = e_0 \land v = U) \lor (\exists z.\,\exists s.\, s \in A \land \mathrm{Sing}(s, z) \land \mathrm{Sing}(p, s) \land \exists y.\, R(z, y) \land \mathrm{Sing}(v, y))`$. For `S`-Union $`\bigcup_S A`$, note that $`A \in U(A)`$ and transitivity of $`U(A)`$ imply every $`s_y \in z \in s_z \in A`$ lies in $`U(A)`$. Take $`d = e_0`$ and $`\psi(v, p) \equiv (p = e_0 \land v = U(A)) \lor (\exists z.\,\exists y.\, z \in_S A \land v \in z \land \mathrm{Sing}(v, y) \land \mathrm{Sing}(p, v))`$.
     - **`S`-Infinity:** Apply $`\mathrm{Hull}_0`$ with $`d = e_0`$ and $`\psi(v, p) \equiv (p = e_0 \land \mathrm{Sing}(v, e_0)) \lor (p \neq e_0 \land \mathrm{Sing}(v, p))`$. At $`p = e_0`$, $`\mathrm{hb}(w, e_0)`$ puts some $`u_0 \in w`$ with $`\mathrm{Sing}(u_0, e_0)`$, so the `S`-empty set $`e_0`$ satisfies $`e_0 \in_S w`$. Whenever $`x \in_S w`$, pick $`u \in w`$ with $`\mathrm{Sing}(u, x)`$. Since $`u \subseteq u`$ and $`u \neq e_0`$, two applications of subset closure yield first $`v \in w`$ with $`\mathrm{Sing}(v, u)`$ (via $`\mathrm{hb}(w, u)`$) and then $`v' \in w`$ with $`\mathrm{Sing}(v', v)`$ (via $`\mathrm{hb}(w, v)`$, as $`v \subseteq v`$ and $`v \neq e_0`$). Then $`v \in_S w`$, and for all $`z`$, $`z \in_S v \iff \exists t.\, (\mathrm{Sing}(t, z) \land t = u) \iff z = x`$, so $`v`$ is an exact `S`-singleton of $`x`$, establishing Zermelo's Axiom of Infinity in $`(\overline{M}, \in_S)`$.
     - **`S`-Power Set (up to `∈_S`-extensionality):** Let $`U = U(A)`$, pick any $`s_U`$ with $`\mathrm{Sing}(s_U, U)`$, and let $`U' = \mathrm{tc}(s_U)`$ (so $`U \in U'`$ and $`A \subseteq U \subseteq U'`$). For any set $`B`$, the `S`-Separation witness $`B_{\mathrm{cap}} = \{z \in_S A : z \in_S B\}`$ constructed above satisfies $`U \in B_{\mathrm{cap}}`$ (hence $`B_{\mathrm{cap}} \neq e_0`$) and has every raw element in $`\{U\} \cup A \subseteq U'`$ (hence $`B_{\mathrm{cap}} \subseteq U'`$). Apply $`\mathrm{Hull}_0`$ with $`d = e_0`$ and $`\psi(v, p) \equiv (p = e_0 \land v = U') \lor (p \neq e_0 \land \mathrm{Sing}(v, p))`$ to obtain $`w_0`$. Because the second disjunct is guarded by $`p \neq e_0`$, $`v = U'`$ is the unique solution at $`p = e_0`$, so $`\mathrm{hb}(w_0, e_0)`$ forces $`U' \in w_0`$. Then for every $`B`$, since $`B_{\mathrm{cap}} \subseteq U' \in w_0`$ and $`B_{\mathrm{cap}} \neq e_0`$, $`\mathrm{hb}(w_0, B_{\mathrm{cap}})`$ puts a singleton of $`B_{\mathrm{cap}}`$ into $`w_0`$, i.e. $`B_{\mathrm{cap}} \in_S w_0`$. Finally, `S`-Separation trims $`w_0`$ to $`P = \{X \in_S w_0 : \forall z.\, (z \in_S X \to z \in_S A)\}`$, so every $`B \subseteq_S A`$ (including the empty subset, since $`U \in B_{\mathrm{cap}}`$ still ensures $`B_{\mathrm{cap}} \neq e_0`$) has an $`\in_S`$-coextensional representative $`B_{\mathrm{cap}} \in_S P`$.
  7. **Extensionality, Foundation, Choice:** Inside $`(\overline{M}, \in_S)`$ (which has Empty, Pairing, Union, Separation, Collection, Infinity, Transitive Closure $`\mathrm{tc}_S(x) = \mathrm{tc}(s_x)`$ for any $`\mathrm{Sing}(s_x, x)`$, and weak Power Set), `S`-Kuratowski pairs $`\mathrm{KPair}_S(q, a, b)`$ are injective using only genuine `=` in $`\overline{M}`$ (without Extensionality). Using iterated weak `S`-Power Set on $`T = \mathrm{tc}_S(\{x, y\}_S)`$, Aczel bisimulation $`x \approx y`$ (existence of a back-and-forth closed binary `S`-relation $`R`$ on $`T`$ containing $`(x, y)`$) is first-order definable in $`(\overline{M}, \in_S)`$. Quotienting $`(\overline{M}, \in_S)`$ by $`\approx`$ yields a genuine model of extensional $`\mathrm{ZF}^-`$ (ZF without Foundation). Restricting to its well-founded part $`\mathrm{WF}`$ yields a model of $`\mathrm{ZF}`$, and restricting to Godel's constructible universe $`L^{\mathrm{WF}}`$ yields a model of $`\mathrm{ZFC}`$.

Therefore $`\mathrm{Con}(\mathrm{Hull}_0) \iff \mathrm{Con}(\mathrm{ZFC})`$. $`\square`$

*(Theorem 1' for `ZF-1`, used in companion artifacts `con-zf1-1413.blc` and `con-zf1-1429.blc`, follows directly: $`\mathrm{ZF} \vdash \mathrm{ZF\text{-}1}`$ via $`C_0 = \bigcup_{u \in \mathcal{P}(a)} S(u)`$, and $`\mathrm{ZF\text{-}1} \vdash \mathrm{Hull}_0`$ in 3 lines by setting $`a = d`$, since $`d \subseteq d`$ is reflexive and $`\forall u \subseteq a \implies \mathrm{hb}(w, d)`$ while $`\forall y \in w.\, u \subseteq y \implies \mathrm{hb}(w, u)`$.)*

---

### 4.2 Theorem 2: Exact Soundness and Completeness of the Fixed-Relation `pow_fn` Cut-Free CPS Tableau (`con-hull0-1385.blc`)

At stage $`D = 0, 1, 2, \dots`$, the outer `Y` loop maintains:
- `gn_D` = $`[0, 1, \dots, D-1]`$ (starting at `gn_0 = F = []` with `gn_{D+1} = 0 :: map sc gn_D`).
- `gf_D` = all pure-$`\in`$ HOAS formulas built by $`D`$ rounds of atoms `E (e i) (e j)` ($`i, j \in \mathrm{gn}_{D-1}`$), `Nand`, and `Q` (`All`). Starting from `gf_0 = []`, we get $`\lvert \mathrm{gf}_0 \rvert = 0`$, $`\lvert \mathrm{gf}_1 \rvert = 0`$, $`\lvert \mathrm{gf}_2 \rvert = 1`$ (`[E (e 0) (e 0)]`), $`\lvert \mathrm{gf}_3 \rvert = 6`$, $`\lvert \mathrm{gf}_4 \rvert = 51`$, and in general $`\lvert \mathrm{gf}_D \rvert = G_D \le 2^{2^D}`$. Every formula $`\phi \in \mathrm{gf}_D`$ reads only de Bruijn indices $`< D - 1`$ (under $`k`$ inner `Q`s, $`< D - 1 + k`$), while `gn_D (\u. Q)` pushes $`D`$ universal binders and `pu` pushes $`2`$ more ($`D + 2 + k > D - 1 + k`$), so the dummy initial env `e0 = gn` is **mathematically unreachable**.
- `fl_D` = $`F_D`$ with $`F_0 = 2`$ and $`F_{D+1} = F_D^{F_D}`$ (`2, 4, 256, 256^256, ...`).
- Domain bound `M_D = (fl_D fl_D) fl_D` = $`F_D^{(F_D^{F_D})}`$ (`16, 4^{256} = 2^{512}, 256^{256^{256}} = 2^{2^{2051}}, ...`).

**Crucial In-Bounds Lemma ($`n_{\max}(D, F_D) < M_D`$ uniformly across every branch for every $`D \ge 0`$):**
Each `step` call freezes the current `(al_t, n_t)` and instantiates every $`f \in \mathrm{al}_t`$ at every $`m \in \{0, \dots, n_t - 1\}`$ ($`\lvert \mathrm{al}_t \rvert \cdot n_t`$ instantiations). Each formula in `al` is a subformula of some $`\mathrm{Hull}_0(\phi)`$ ($`\phi \in \mathrm{gf}_D`$), whose syntactic `All`-node count is bounded by $`B_D = \lvert \mathrm{gn}_D \rvert + 9 + 5 \cdot \mathrm{all}_{\max}(\mathrm{gf}_D) \le D + 9 + 5 \cdot 2^{D-2}`$ (for `ZF-1`: $`\lvert \mathrm{gn}_D \rvert + 9 + 3 \cdot \mathrm{all}_{\max}(\mathrm{gf}_D)`$). Thus along **every** tableau branch (both truth-preserving and off-path branches), one `step` round satisfies $`\lvert \mathrm{al}_{t+1} \rvert, n_{t+1} \le (B_D + 1) \cdot \lvert \mathrm{al}_t \rvert \cdot n_t`$. Setting $`U_t = \max(\lvert \mathrm{al}_t \rvert, n_t, 2)`$, we get $`U_{t+1} \le (B_D + 1) U_t^2`$, hence after $`F_D`$ steps:

```math
n_{\max}(D, F_D) \;\le\; U_{F_D} \;\le\; \big((B_D + 1) \cdot U_0\big)^{2^{F_D}}.
```

Check every stage $`D \ge 0`$:
- $`D = 0, 1`$ (`con-hull0-1385`): $`\mathrm{gf}_0 = \mathrm{gf}_1 = \emptyset`$, so $`n_{\max} = 1 < 16 = M_0`$ and $`1 < 2^{512} = M_1`$. (For `con-zf1-1413` at $`D = 1`$: $`G_1 = 1, B_1 = 11, F_1 = 4 \implies \log_2 n_{\max} \le 69.77 \ll 512 = \log_2 M_1`$.)
- $`D = 2`$: $`G_2 = 1`$, $`F_2 = 256`$, $`B_2 = 11`$, $`U_0 = 2 \implies U_{256} \le 24^{2^{256}} < 2^{2^{258.20}} \ll 2^{2^{2051}} = M_2`$.
- $`D \ge 3`$: $`F_D \ge 2^{2048}`$ and $`G_D, B_D \ll F_D`$, so $`U_{F_D} \le (F_D^2)^{2^{F_D}} = F_D^{2 \cdot 2^{F_D}} \ll F_D^{F_D^{F_D}} = M_D`$.

Hence `E i j` is **never** evaluated at $`i \ge M_D`$ or $`j \ge M_D`$ on **any** branch, including off-path branches evaluated first by normal-order `Nand`, so `pow`'s out-of-bounds base `(\c. c c)` is mathematically unreachable on all valid runs.

**Theorem 2 (`con-hull0-1385.blc` normalizes to `I = \z. z` iff `ZFC ⊢ ⊥`):**
1. **Soundness (`halts => ZFC ⊢ ⊥`):** Suppose $`\mathrm{ZFC}`$ is consistent. By Theorem 1, $`\mathrm{Hull}_0`$ is consistent, so by Godel's Completeness Theorem it has a model $`\mathcal{M} = (A, R)`$ with $`A \neq \emptyset`$ (necessarily infinite, though only finitely many elements are ever queried at any finite stage $`D`$). Fix any stage $`D \ge 0`$. By recursion on the tableau tree (starting at $`c_0 \in A`$ arbitrarily, and assigning to each fresh constant $`n`$ allocated by `All-R` on $`\neg\forall x.\, \theta(x)`$ a true witness $`c_n \in A`$ falsifying $`\theta`$ in $`\mathcal{M}`$), there exists a truth-preserving branch where every formula on the LHS (`T`) holds in $`\mathcal{M}`$ and every formula on the RHS (`F`) fails in $`\mathcal{M}`$ under the assignment $`i \mapsto c_i`$ ($`0 \le i < n_{\max}(D, F_D) < M_D`$). Define the finite relation $`E_{\mathcal{M}}(i, j) :\equiv R(c_i, c_j)`$ for $`0 \le i, j < M_D`$. Since `pow (pow [tr, Ng tr])` exhaustively folds over all $`2^{M_D^2}`$ relations $`E : \{0, \dots, M_D-1\}^2 \to \{\mathrm{tr}, \mathrm{Ng}\,\mathrm{tr}\}`$, it visits $`E_{\mathcal{M}}`$. On $`E_{\mathcal{M}}`$, every off-path branch stays in bounds ($`< M_D`$) and terminates cleanly to `T` or `F`, while the truth-preserving branch never hits a false atom, reaches the fuel leaf `(\al.\n. F)`, and returns `F`. Thus the conjunction over all $`E`$ returns `F` at every stage $`D \ge 0`$, so `con-hull0-1385.blc` diverges forever and never normalizes.
2. **Completeness (`ZFC ⊢ ⊥ => halts to I`):** Suppose $`\mathrm{ZFC} \vdash \bot`$. By Theorem 1, $`\mathrm{Hull}_0 \vdash \bot`$, so by compactness there is a finite subset $`\Gamma \subseteq \mathrm{Hull}_0`$ that is unsatisfiable. Choose $`D`$ large enough that $`\Gamma \subseteq \{\mathrm{Hull}_0(\phi) : \phi \in \mathrm{gf}_D\}`$ and $`F_D`$ exceeds the height of a finite cut-free semantic tableau refutation of $`\Gamma`$ (existence guaranteed by completeness of Smullyan's cut-free analytic tableau for $`\{\mathrm{Nand}, \forall\}`$ with round-robin `All-L` instantiation over all active constants $`0, \dots, n-1`$ and fresh-constant `All-R` allocation $`n \mapsto n+1`$). In that finite tableau, every branch closes by deriving both $`E(i, j)`$ and $`\neg E(i, j)`$ for some $`i, j < n_{\max}(D, F_D) < M_D`$. For every fixed relation $`E \in \{\mathrm{tr}, \mathrm{Ng}\,\mathrm{tr}\}^{M_D \times M_D}`$, either $`E(i, j) = \mathrm{tr}`$ (so $`\neg E(i, j)`$ immediately returns `T`) or $`E(i, j) = \mathrm{Ng}\,\mathrm{tr}`$ (so $`E(i, j)`$ immediately returns `T`). Hence every branch closes to `T` for every $`E`$, `pow (pow ...)` returns `T`, and the outer loop returns exact closed normal form `I = \z. z`. $`\square`$

---

## 5. Subtle Traps Caught and Eliminated During Development

1. **`PureProof` `eqN` / missing `\r.` typo caught by Gate 6:** Early `PureProof` prototypes wrote `pq (\s2.\x.\y. eqN i (eqN j ... y) x (\a.\b. T))` (missing the fold accumulator `\r.` and misordering `eqN` args). Zero-trust Gate 6 caught it in 0.5s on `Modus Ponens`. Fixed to `pq (\s2.\x.\y.\r. eqN i x (eqN j y (s2 (\t.\u. sd u t) sd (\a.\b. T) r) r) r)` and re-verified 8/8 PASS.
2. **`BadSwap` at manually shrunk `M = 3, fuel = 2`:** Allocating `x = 1, y = 2` at `fuel = 1` and `x = 3 >= M = 3` at `fuel = 2` hit `pow`'s out-of-bounds `(\c. c c)` when `M` was manually lowered to `3` in Gate 6. Confirmed mathematically (in the real loop $`M_D = F_D^{F_D^{F_D}} \gg n_{\max}`$ always holds) and added canonical unbounded-domain `fuel = 2` countermodel checks on $`(\mathbb{N}, >)`$ for `BadSwap` and `E_neq` for `Hull_0(v ∈ v)`.
3. **`ZF-1` / `Hull_0` math traps rejected early:** (a) $`u \subseteq a \cup \bigcup w`$ fails to close in $`\omega`$ steps, (b) `All-L` instantiating $`v \ge n`$ collides with future `All-R` eigenvariables (unsound), (c) `M = fl fl` is too small at $`D = 2`$ ($`256^{256} \ll 2^{2^{258.2}}`$), so `M = (fl fl) fl` is mandatory, (d) `ZF-1` with fixed $`a`$ in Part 1 is inconsistent in ZFC, (e) $`V_4`$ finite-set check of `S`-Separation needs elements of rank $`\le 1`$ so `{{z}}` has rank $`\le 3 \in V_4`$.

---

## 6. Zero-Trust 8-Gate Verification Log (`48 / 48` Gates Passed)

Executed via `ulimit -v 2097152 && python3 -IB verify_con_zfc.py` ([verify_con_zfc.py](verify_con_zfc.py), which exits non-zero under `python3 -O` via an explicit `if not __debug__:` guard):
- **Gate 1 (Raw `.blc` hygiene, prefix-free closure, exact bit length, and on-disk SHA-256):** PASS for all 6 artifacts (zero trailing whitespace/newline, exact `wc -c` == bit length, exact on-disk `sha256sum` matches manifest).
- **Gate 2 (Strict pinned Tromp AIT single-binder multi-line `.lam`):** PASS (`0` hidden $`\beta`$-steps, bit-for-bit match to `.blc`).
- **Gate 3 (Open pure-$`\beta`$ `eta=False` equivalence to `.textbook.lam`):** PASS for all 6 (including double-check vs standard `Y`-based textbook for all `[M_DB]`-opaque artifacts).
- **Gate 4 (Verbatim FOL AST decoding from `.textbook.lam`):** PASS on 4 distinct schemas (`v ∈ v`, `v ∈ p`, `v ∈ d`, `∀q. ¬(q ∈ v ∧ p ∈ p1)`), `100%` closed, `0` `w`-capture.
- **Gate 5 (Concrete `V_4` finite-set verification):** PASS (Empty, Singleton, Pair, Transitive Hull `tc(x)`, exact `S`-Separation via non-singleton $`U`$, and guarded `p != e_0` `S`-Power Set construction).
- **Gate 6 (Exhaustive FOL completeness and adversarial soundness on literal extracted engine):** PASS. All 10 validities/Russell-UNSAT closed to `T` (`MP`, `DN`, `Explosion`, `Peirce`, `Contraposition`, `UI`, `Nonempty`, `All-dist`, `ValidSwap`, `Russell`). All 5 adversarial non-validities (`P -> Q`, `BadSwap`, `Sep'(z notin z)`, `ZF-1(v in v)`, `Hull_0(v in v)`) plus `fuel=2` unbounded countermodels `(N, >)` and `E_neq` returned `F`.
- **Gate 7 (Unbounded positive controls on literal outer `Y` loop):** PASS. Trivial contradiction, quantifier contradiction, and Naive Russell Comprehension all normalized to exact `I = \z. z` (with zero patching on `PureProof`, and patching only `(fl fl fl) -> 2/3` on `FixedE`).
- **Gate 8 (Bounded non-collapse sanity probe + `gf` cardinality):** PASS. Unmodified outer loop unrolled through active axiom stages (`D=0..2` for `gn_0=F`, `D=0..1` for `gn_0=[0]`) returned `F` across `M=2` (16 rels) and `M=3` (512 rels) (and 0-patch on `PureProof`), with `|gf_0..3| = (0, 0, 1, 6)` / `(0, 1, 6, 51)`.

---

## 7. Realized Companion Artifacts in This Milestone Package

The `FixedE` (`pow_fn`) + Dual-`E` architecture developed here powers the companion subfamilies staged alongside `con-zfc/`:

| Companion Subfamily | Prior Baseline | Achieved Size | Delta | Package Directory |
|---|---:|---:|---:|---|
| `BBλ(ZFC)` (`FixedE` / `PureProof`) | `3,213b` | **`2,340b`** / `2,510b` | **-873b (-27.2%)** | [`../bb-zfc/`](../bb-zfc/AUDIT_WALKTHROUGH.md) |
| `Con(ZF(j) + DC + Reinhardt)` | `2,861b` (no `DC`) | **`2,638b`** (with `DC_chain`) | **-223b** (and adds `DC`) | [`../large-cardinals/`](../large-cardinals/AUDIT_WALKTHROUGH.md) |
| `Con(ZF + Berkeley)` | `4,376b` | **`3,786b`** | **-590b (-13.5%)** | [`../large-cardinals/`](../large-cardinals/AUDIT_WALKTHROUGH.md) |
