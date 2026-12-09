# Audit Walkthrough: Sub-1,400-Bit Pure BLC `Con(ZFC)` (`1,385` Bits)

*maxilism · CC BY 4.0*

**Attribution:** The standalone `Con(ZFC)` shortest-undecidable-BLC-term problem and the Binary Lambda Calculus (BLC) wire format and pinned `Lambda.lhs` single-binder grammar are due to **John Tromp**.

This document separates the `Con(ZFC)` release family into three auditable layers: mathematical specification (`.textbook.lam`), pure-$`\beta`$ compression (`.textbook.lam` $`\leftrightarrow`$ `.blc`), and bit-for-bit encoding (`.lam` $`\to`$ `.blc`) with adversarial verification criteria. Full proofs and the architecture shootout appear in [PROOF.md](PROOF.md).

---

## Release Manifest

Every deliverable is a closed pure BLC term that normalizes under pure $`\beta`$-reduction to $`I = \lambda z.\, z`$ **if and only if** `ZFC` proves $`\bot`$.

| Deliverable | Engine and Axiom Schema | Opaque Basis | Bits | Nodes | `.lam` Lines | `.textbook.lam` | On-Disk SHA-256 (`.blc`) |
|---|---|---|---:|---:|---:|---:|---|
| `con-hull0-1385.blc` | `FixedE` (`pow_fn`) + Dual-`E` `Hull_0` + `gn_0 = F` | `[M]` (+ std-`Y`) | **1,385** | 514 | 113 | 1,877b (509n) | `b96b0d770590445f5722be1839c17db196d03c945178dad75a7ddfc6db16ab27` |
| `con-hull0-1401-yopq.blc` | `FixedE` (`pow_fn`) + Dual-`E` `Hull_0` + `gn_0 = F` | `[Y]` intact | **1,401** | 518 | 111 | 1,870b (506n) | `454bdbbfe77dc366e434eadd1eda8a46214eca04471d6b1ddc5ebe4bf569f1a6` |
| `con-zf1-1413.blc` | `FixedE` (`pow_fn`) + `ZF-1` + `gn_0 = [0]` | `[M]` (+ std-`Y`) | **1,413** | 532 | 114 | 2,018b (528n) | `313546281a462512178f24571eba96d915924da23c0c4f7b67380ea46f0da487` |
| `con-zf1-1429.blc` | `FixedE` (`pow_fn`) + `ZF-1` + `gn_0 = [0]` | `[Y]` intact | **1,429** | 536 | 115 | 2,011b (525n) | `4fd0c24db1d16ba1c7b1a967d71fa72549a6af2883165901ebe1cd00154d567b` |
| `con-hull0-pureproof-1516.blc` | `PureProof` (`eqN`, zero `pow_fn`) + Dual-`E` `Hull_0` | `[M]` (+ std-`Y`) | **1,516** | 551 | 123 | 1,947b (542n) | `e113db832dcc3ef5aef881d939298bba08f9c67aa2aefeacb82791573645c9a3` |
| `con-hull0-pureproof-1526-yopq.blc` | `PureProof` (`eqN`, zero `pow_fn`) + Dual-`E` `Hull_0` | `[Y]` intact | **1,526** | 547 | 118 | 1,940b (539n) | `b67fbe47d7ce3b6a4cc4516b4df5a342dcd1fe0d84719687b1daacd95d0ae0a6` |

---

## Layer 1: Mathematical Specification (`.textbook.lam`)

### 1.1 Equality-Free Single-Schema Set Theory `Hull_0` (`G_B2`) and Equiconsistency with `ZFC`

Work in pure first-order logic over a single binary relation symbol $`E`$ with **no primitive equality** and **no base axioms**. Interpret $`E(u, z)`$ as dual membership $`z \in u`$, and write $`p \subseteq u :\equiv \forall t.\, (t \in p \to t \in u)`$. For every pure-$`\in`$ formula $`\phi(v, p, \vec{q})`$ (equivalently $`\psi :\equiv \neg\phi`$), the single schema $`\mathrm{Hull}_0(\phi)`$ is the universal closure:

```math
\mathrm{Hull}_0(\phi) \;:\equiv\; \forall \vec{q}.\, \forall d.\, \exists w.\, \Big(\mathrm{hb}_\phi(w, d) \;\land\; \forall u \in w.\, \big((\neg\forall p.\, \phi(u, p, \vec{q})) \;\land\; \forall p.\, (p \subseteq u \to \mathrm{hb}_\phi(w, p))\big)\Big),
```

where $`\mathrm{hb}_\phi(w, p) :\equiv (\forall v \in w.\, \phi(v, p, \vec{q})) \to \forall v.\, \phi(v, p, \vec{q})`$, i.e., $`(\exists v.\, \psi(v, p, \vec{q})) \to \exists v \in w.\, \psi(v, p, \vec{q})`$.

**Theorem 1 ($`\mathrm{Con}(\mathrm{Hull}_0) \iff \mathrm{Con}(\mathrm{ZFC})`$):**
1. **Soundness ($`\mathrm{ZFC} \vdash \mathrm{Hull}_0(\phi)`$):** In $`V \models \mathrm{ZFC}`$, define $`S(p)`$ via Scott's trick as the set of minimal-rank witnesses $`v`$ to $`\psi(v, p, \vec{q})`$ (or $`\emptyset`$ if none exist). Iterate $`C_0 = S(d)`$, $`D_n = \bigcup_{u \in C_n} \mathcal{P}(u)`$, $`C_{n+1} = C_n \cup \bigcup_{p \in D_n} S(p)`$, and take $`w = \bigcup_{n < \omega} C_n`$. Then $`w`$ satisfies seed (`hb(w, d)`), support ($`\forall u \in w.\, \exists p.\, \psi(u, p, \vec{q})`$), and subset closure ($`\forall u \in w.\, \forall p \subseteq u.\, \mathrm{hb}(w, p)`$). Allowing $`d = e\, F`$ to also appear among $`\vec{q}`$ is a specialization of $`\forall \vec{q}\,\forall d`$, hence sound.
2. **Completeness ($`\mathrm{Con}(\mathrm{Hull}_0) \implies \mathrm{Con}(\mathrm{ZFC})`$):** Let $`M = (D, \in) \models \mathrm{Hull}_0`$.
   - *Leibniz Congruence `=_L`:* Define $`x =_L y :\equiv \forall c.\, (x \in c \leftrightarrow y \in c)`$. For any pure-$`\in`$ $`\theta(v, \vec{r})`$ with $`x =_L y`$ and $`\theta(x, \vec{r})`$, instantiating $`\mathrm{Hull}_0`$ at $`\psi(v, p) \equiv \theta(v, \vec{r}) \land (v =_L x)`$ puts some $`v_0 \in w`$ with $`v_0 =_L x`$, hence $`y \in w`$, whence support gives $`\theta(y, \vec{r})`$. Thus $`\overline{M} = M/(=_L)`$ models FOL with genuine equality `=` and all $`\{\in, =\}`$-instances of $`\mathrm{Hull}_0`$ (without assuming Extensionality).
   - *Non-Extensional `S`-Sets in $`\overline{M}`$:* Fix an empty set $`e_0`$ ($`\psi \equiv \bot`$). Define $`\mathrm{Sing}(s, x) :\equiv \forall z.\, (z \in s \leftrightarrow z = x)`$. Singletons exist ($`\psi \equiv (v = x)`$), are nonempty ($`s \neq e_0`$), and uniquely determine their element. Unordered pairs $`\{a, b\}`$ exist: if $`a = b`$ take a singleton, otherwise WLOG $`a \neq e_0`$ (even if $`a`$ is a second empty set distinct from $`e_0`$, $`e_0 \subseteq a`$ holds vacuously), and $`\psi \equiv (p = a \land v = a) \lor (p = e_0 \land v = b)`$ with $`d = a`$ yields $`\{a, b\}`$. Transitive hulls $`\mathrm{tc}(x)`$ exist via $`d = e_0`$ and $`\psi \equiv (p = e_0 \land v = x) \lor \mathrm{Sing}(p, v)`$. Forming $`U(A) = \mathrm{tc}(\{\{A, e_0\}, \{e_0, s_0\}\})`$ (with $`\mathrm{Sing}(s_0, e_0)`$) gives a non-singleton transitive superset of $`A`$ containing $`A`$ and $`\ge 2`$ distinct elements.
   - *`S`-Membership:* Set $`x \in_S y :\equiv \exists s.\, (\mathrm{Sing}(s, x) \land s \in y)`$. Because $`U(A)`$ is not a singleton, `Hull_0` yields `S`-Separation ($`w`$ has all raw elements in $`\{U(A)\} \cup A`$), `S`-Pairing, `S`-Union, `S`-Collection, Zermelo `S`-Infinity ($`\psi \equiv (p = e_0 \land \mathrm{Sing}(v, e_0)) \lor (p \neq e_0 \land \mathrm{Sing}(v, p))`$ with $`d = e_0`$), and weak `S`-Power Set (using $`U' = \mathrm{tc}(s_{U(A)})`$ and guarding the second disjunct by $`p \neq e_0`$ so $`U' \in w_0`$, while every `S`-Separation subset $`B_{\mathrm{cap}} \ni U(A)`$ satisfies $`B_{\mathrm{cap}} \neq e_0`$ and $`B_{\mathrm{cap}} \subseteq U'`$).
   - *Interpretation of `ZFC`:* Kuratowski `S`-pairs are injective under genuine `=` in $`\overline{M}`$. Quotienting $`(\overline{M}, \in_S)`$ by definable Aczel bisimulation $`\approx`$ yields extensional $`\mathrm{ZF}^-`$, restricting to $`\mathrm{WF}`$ yields $`\mathrm{ZF}`$, and restricting to $`L^{\mathrm{WF}}`$ yields $`\mathrm{ZFC}`$.

For companion artifacts `con-zf1-1413.blc` and `con-zf1-1429.blc`, `ZF-1` is sound in `ZFC` via $`C_0 = \bigcup_{u \in \mathcal{P}(a)} S(u)`$ and derives $`\mathrm{Hull}_0`$ immediately by setting $`a = d`$ (using reflexivity $`d \subseteq d`$).

### 1.2 Cut-Free CPS Tableau and `M_D` In-Bounds Lemma

The proof engine is a cut-free Smullyan analytic tableau over $`\{\mathrm{Nand}, \forall\}`$ in continuation-passing style, with `sd = T` (LHS / asserted true) and `sd = F` (RHS / asserted false):
- `Nand a b`: on LHS (`T`), splits into `a F` and `b F` (both branches must close). On RHS (`F`), adds `a T` and `b T` sequentially.
- `All f`: on LHS (`T`), appends `f` to the active universal list `al`. On RHS (`F`), allocates fresh constant `n`, runs `f n F`, and advances `n` to `sc n`.
- `step`: freezes `(al_t, n_t)` and instantiates every $`f \in \mathrm{al}_t`$ on every active constant $`0 \le m < n_t`$.

At outer stage $`D = 0, 1, 2, \dots`$, `fl_D` $`= F_D`$ starts at $`F_0 = 2`$ and evolves via $`F_{D+1} = F_D^{F_D}`$ (`2, 4, 256, 2^{2048}, ...`). For `con-hull0-1385.blc`, `gn_0 = F = []` yields `|gf_0..4| = (0, 0, 1, 6, 51)`. Every $`\phi \in \mathrm{gf}_D`$ reads de Bruijn indices $`< D - 1`$ (under $`k`$ inner `Q`s, $`< D - 1 + k`$), while `gn (\u. Q)` and `pu` push $`D + 2`$ binders, so the dummy environment `e0 = gn` is unreachable.

In `FixedE`, `M_D = (fl_D fl_D) fl_D` $`= F_D^{F_D^{F_D}}`$ (`16, 2^{512}, 2^{2^{2051}}, ...`), and `pow (pow [tr, Ng tr])` folds over all $`2^{M_D^2}`$ finite relations $`E : \{0, \dots, M_D - 1\}^2 \to \{\mathrm{tr}, \mathrm{Ng}\,\mathrm{tr}\}`$. Along **every** tableau branch (including off-path branches evaluated by `Nand-L`), each `step` round satisfies $`U_{t+1} \le (B_D + 1) U_t^2`$ where $`U_t = \max(\lvert \mathrm{al}_t \rvert, n_t, 2)`$ and $`B_D \le D + 9 + 5 \cdot \mathrm{all}_{\max}(\mathrm{gf}_D)`$, giving:

```math
n_{\max}(D, F_D) \;\le\; \big((B_D + 1) U_0\big)^{2^{F_D}} \;<\; F_D^{F_D^{F_D}} \;=\; M_D \qquad (\forall D \ge 0).
```

Specifically, at $`D = 0, 1`$ (`con-hull0-1385`), $`\mathrm{gf}_D = \emptyset`$ so $`n_{\max} = 1 < 16 = M_0`$. At $`D = 2`$, $`B_2 = 11`$, $`U_0 = 2`$, $`F_2 = 256 \implies \log_2^2 n_{\max} \le 258.20 \ll 2051.0 = \log_2^2 M_2`$. At $`D \ge 3`$, $`2 \cdot 2^{F_D} \ll F_D^{F_D}`$. Thus out-of-bounds indices $`\ge M_D`$ are never queried.

**Soundness and Completeness:**
- If $`\mathrm{ZFC}`$ is consistent, $`\mathrm{Hull}_0`$ has a model $`\mathcal{M} = (A, R)`$. At any stage $`D`$, tracing a truth-preserving branch assigns elements $`c_i \in A`$ ($`0 \le i < n_{\max} < M_D`$) to allocated constants. The finite restriction $`E_{\mathcal{M}}(i, j) = R(c_i, c_j)`$ is visited by `pow (pow ...)` and leaves that branch open (`F`), so the term diverges forever. (No finite model of `Hull_0` is required.)
- If $`\mathrm{ZFC} \vdash \bot`$, compactness and completeness of Smullyan's tableau give a finite closed tableau at some stage $`D`$ where every branch contains a complementary pair $`E(i, j)`$ and $`\neg E(i, j)`$ ($`i, j < M_D`$). Every $`E`$ closes every branch to `T`, so the outer loop halts to $`I = \lambda z.\, z`$.

### 1.3 Variants: `[M]`-Opaque vs `[Y]`-Opaque vs `PureProof`

| Variant | Fixed-Point Basis | Closure Mechanism | Direct Small-Stage Execution |
|---|---|---|---|
| `con-hull0-1385.blc` | `[M = \x. x x]` (+ std-`Y` checked) | `FixedE` (`pow_fn` over $`M_D \times M_D`$) | Requires shrinking `M_D` to test `D >= 0` directly |
| `con-hull0-1401-yopq.blc` | `[Y]` intact (`+16b`) | `FixedE` (`pow_fn` over $`M_D \times M_D`$) | Requires shrinking `M_D` to test `D >= 0` directly |
| `con-hull0-pureproof-1516.blc` / `1526-yopq.blc` | `[M]` / `[Y]` (`+131b` / `+125b`) | `PureProof` (`eqN` + literal list `pq`, zero `pow_fn`, zero $`M_D`$ tower) | Executes unmodified stages `D = 0..2` and positive controls with **zero patching** |

---

## Layer 2: Compression and Machine-Checked Pure-$`\beta`$ Equivalence

Relative to the `1,785`-bit Natural Deduction baseline (`con-zf2-1785.blc`, `591` nodes), the `-400`-bit reduction to `1,385` bits (`514` nodes) decomposes as follows:

| Architectural / Lambda-Calculus Rewrite | Bit Impact | Effect |
|---|---:|---|
| Final-Tagless HOAS (`All (\v. ...)`, `push e v`) | **-281b** | Eliminates de Bruijn variable shifting (`mV`) and `lift`. |
| `FixedE` (`pow_fn` enumerating `E : [tr, Ng tr]^{M x M}`) | **-100b** vs `eq` (+150b for `pow`, net **-131b** vs `PureProof`) | Eliminates structural `eq` and literal-list `pq` threading. `E u z` directly evaluates as a CPS branch transformer. |
| Cut-free `{Nand, All}` CPS tableau vs Gentzen `NK` | **-195b** | Eliminates context `G`, Modus Ponens, `ImpI`, and `DN`. |
| Equality-free `Hull_0` vs `Sep' + GC` (`ZF-2`) | **-130b** net | Single schema replaces two schemas and auxiliary helpers. |
| Dual membership `E u z := z ∈ u` | **-14b** | Removes `(\t. E t u)` abstraction inside subset checks (`BI (E p) (E u)`), preserving symmetry of `pow`. |
| Empty initial variable list `gn_0 = F` | **-12b** | Replaces `[0]` with `F` (`6b`), shifting `gf` by one stage while preserving `e0` unreachability. |
| Pure-$`\beta`$ let-hoisting, argument permutation, subterm factoring | **-492b** vs `.textbook.lam` (`1,877b` $`\to`$ `1,385b`) | Compresses curried redexes, duplicates, and de Bruijn index depths with zero semantic edits. |

**Machine-checked pure-$`\beta`$ verification (`eta = False`):**
- `[Y]`-opaque deliverables (`1,401b`, `1,429b`, `1,526b`) normalize identically to their `.textbook.lam` with standard `Y = \f. (\x. x x) (\x. f (x x))` held opaque.
- `[M]`-opaque deliverables (`1,385b`, `1,413b`, `1,516b`) normalize identically to both their `M`-factored `.textbook.lam` and the standard-`Y` rewrite with `M = \x. x x` held opaque.

---

## Layer 3: Bit-for-Bit Encoding (`.lam` $`\to`$ `.blc`) and Independent Audit Checklist

### 3.1 Encoding Invariants

- All six `.blc` files are pure ASCII `{0,1}` with **zero trailing newline** (`wc -c` equals bit length, and on-disk `sha256sum` matches the manifest).
- All six `.lam` files are multi-line (`111` to `123` lines), strict single-binder syntax (`\a.\b.`), compiling bit-for-bit to `.blc` with **zero hidden $`\beta`$-steps**.

### 3.2 One-Command Audit Instructions

With Python 3.10+ (standard library only) in this directory (`con-zfc/`), run the standalone 8-gate verifier (which refuses `python3 -O` via `if not __debug__:`):

```sh
ulimit -v 2097152 && python3 -IB verify_con_zfc.py
```

This runs all 8 gates across all 6 deliverables (`48/48` checks): binary hygiene and SHA-256, strict single-binder `.lam` bit-for-bit compilation, open pure-$`\beta`$ (`eta = False`) equivalence to `.textbook.lam` (plus standard-`Y` cross-check), verbatim Final-Tagless FOL AST decoding across 4 schemas, concrete $`V_4`$ witness checks, 10 FOL validities + 5 adversarial countermodels on the extracted engine, 3 unbounded outer-`Y` positive controls normalizing to $`I`$, and bounded non-collapse probes.

### 3.3 Primary Attack Surfaces for Independent Auditors

| Attack Surface | Concrete Failure Mode to Test | Exact Verification Criterion |
|---|---|---|
| Finite-model trap in `FixedE` | Confusing finite-relation enumeration with requiring a finite model of `ZFC` (which would falsely halt) | Verify that `All-R` allocates fresh constants up to $`n_{\max} < M_D`$ and the fuel leaf returns `F` (open branch). An infinite model $`\mathcal{M} \models \mathrm{Hull}_0`$ restricts to $`E_{\mathcal{M}}`$ on $`\{0, \dots, M_D - 1\}^2`$, leaving a branch open at every $`D`$. Test infinite-only axioms (e.g., `Hull_0(v ∈ v)`, `(ℕ, >)`) at `fuel = 2` returning `F`. |
| Off-path `Nand-L` `M_D` overflow | A non-truth-preserving branch evaluated first by `Nand-L` allocating $`n \ge M_D`$ and hitting `pow`'s out-of-bounds base `(\c. c c)` | Check worst-case recurrence $`U_{t+1} \le (B_D + 1) U_t^2`$ across **all** branches (not just truth-preserving ones): $`n_{\max} \le ((B_D + 1) U_0)^{2^{F_D}} < F_D^{F_D^{F_D}} = M_D`$ for all $`D \ge 0`$. |
| Lemma 2 edge cases without Extensionality | Multiple distinct empty sets breaking Pairing $`\{a, b\}`$, `U(A)` accidentally matching `Sing` in `S`-Separation, or empty subset $`B_{\mathrm{cap}}`$ colliding with $`e_0`$ in `S`-Power Set | Verify: (1) if $`a \neq e_0`$ is a second empty set, $`e_0 \subseteq a`$ still holds vacuously, (2) $`U(A)`$ contains distinct $`e_0, s_0`$ so $`\neg\mathrm{Sing}(U(A), z)`$, (3) $`B_{\mathrm{cap}} \ni U(A)`$ ensures $`B_{\mathrm{cap}} \neq e_0`$ and `p != e_0` guards the second disjunct of `S`-Power Set, (4) `S`-Infinity generates an `S`-singleton chain $`u \to v \to v'`$. |
| `gn_0 = F` dummy environment `e0` reachability | Formula $`\phi \in \mathrm{gf}_D`$ indexing past bound variables into `e0 = gn` | Verify $`\lvert \mathrm{gf}_{0..3} \rvert = (0, 0, 1, 6)`$, max index in $`\mathrm{gf}_D`$ is $`D - 2`$ (under $`k`$ binders, $`D - 2 + k`$), while `gn (\u. Q)` and `pu` push $`D + 2`$ binders. Inject a sentinel `POISON` at `e0` and confirm zero accesses. |
| `PureProof` literal-list matching (`eqN` / `pq`) | Argument swap or missing fold accumulator in `E` causing unsound branch closure or missed contradictions | Run `con-hull0-pureproof-1516.blc` unmodified on all 10 validities (`-> T`), 5 countermodels (`-> F`), and 3 unbounded outer-`Y` contradictions (`-> I`) with zero patching. |
