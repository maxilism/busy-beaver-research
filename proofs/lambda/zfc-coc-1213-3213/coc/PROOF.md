# Airtight Proof of the 1,213-bit Strict CoC `BBλ` Term (`> D^5(99)`)

**Author:** maxilism (CC BY 4.0, 100% original pure Tromp Binary Lambda Calculus)

## 1. Summary of Sealed CoC Champions

| Artifact | System | Iteration Count | Total Bits | Closed Worker | Delta vs `coc-1490` | Normal Form |
|---|---|---|---:|---:|---:|---|
| `release/coc-1213.blc` | **Strict CoC ($`\lambda C`$)** | `16` (`two`-shared) | **1,213** | 1,181 | **-277** (`-584` vs 1,797) | Exact $`C_{\delta_{\text{nc5}}^{16}(2)} > C_{D^5(99)}`$ |
| `release/coc-1217.blc` | **Strict CoC ($`\lambda C`$)** | $`65{,}536`$ (`two`-shared) | **1,217** | 1,181 | **-277** vs `1,494` | Exact $`C_{\delta_{\text{nc5}}^{65536}(2)}`$ |
| `release/coc-worker-1181.blc` | **Strict CoC ($`\lambda C`$)** | Standalone worker | N/A | **1,181** | **-291** vs `1,472` | $`\lambda D.\, C_{\delta_{\text{nc5}}(D)}`$ |
| `release/coc-bp-1271.blc` | **Strict CoC ($`\lambda C`$)** | $`B' = g^4(2)`$ | **1,271** | 1,181 | N/A | Exact $`C_{\delta_{\text{nc5}}^{B'}(2)}`$ |
| `release/coc-exact-1283.blc` | **Strict CoC ($`\lambda C`$)** | `16` (`two`-shared) | **1,283** | 1,251 | **-207** | **Identical** $`C_{\delta^{16}(2)}`$ to `coc-1490.blc` |
| `release/coc-lcp-1202.blc` | **Automath $`\lambda C^+`$** | `16` (`two`-shared) | **1,202** | 1,170 | **-288** (`-595` vs 1,797) | Exact $`C_{\delta_{\lambda C^+}^{16}(2)} > C_{D^5(99)}`$ |

Every `.blc` file is a closed bare Tromp BLC bitstring (`00` abstraction, `01` application, `1^{k+1}0` de Bruijn index $`k`$), with a companion direct-compile `.lam` listing using strict single-binder syntax (`\a.\b.`, matching Tromp's pinned `AIT` `Lambda.lhs` grammar) that compiles **bit-for-bit** to the `.blc` file with zero intermediate $`\beta`$-steps. Each distinct architecture (all CoC deliverables except the clock-only $`B'`$ wrapper `coc-bp-1271`) also ships a readable `.textbook.lam` listing in single-binder syntax proven pure-$`\beta`$ (`eta=False`) equivalent to the `.blc` file (readable `let`-structured form, not bit-identical to the optimized `.blc`).

---

## 2. Five-Shape Unified `{Nil, Cons}` AST (`nc5`) and All-Stages Disjointness

Let $`\mathsf{N} := \lambda n\,c.\, n`$ (`Nil`) and $`\mathsf{C}\, x\, y := \lambda n\,c.\, c\, x\, y`$ (`Cons`), with unary successor $`\mathsf{S}\, x := \mathsf{C}\, \mathsf{N}\, x`$ and variable builder $`\mathsf{V}\, k := \mathsf{S}\,(\mathsf{S}\, k)`$. Every Calculus of Constructions term in de Bruijn normal form is encoded as a binary tree over $`\{\mathsf{N}, \mathsf{C}\}`$:

| CoC Term | `nc5` Binary Tree | Pattern `(x, y)` of `Cons x y` |
|---|---|---|
| $`\square`$ (`Box`) | $`\mathsf{N}`$ | `Nil` |
| $`\star`$ (`Star`) | $`\mathsf{C}\, \mathsf{N}\, \mathsf{N} = \mathsf{S}\, \mathsf{N}`$ | `x = Nil, y = Nil` |
| $`\mathsf{Var}\, k`$ | $`\mathsf{C}\, \mathsf{N}\, (\mathsf{C}\, \mathsf{N}\, k) = \mathsf{S}\,(\mathsf{S}\, k)`$ | `x = Nil, y = Cons Nil k` |
| $`\mathsf{Bind}\, a\, b`$ ($`\lambda x{:}a.\, b`$ or $`\Pi x{:}a.\, b`$) | $`\mathsf{C}\, (\mathsf{C}\, a\, b)\, \mathsf{N}`$ | `x = Cons a b, y = Nil` |
| $`\mathsf{App}\, a\, b`$ | $`\mathsf{C}\, a\, b`$ | `x = a != Nil, y = b != Nil` |

Here de Bruijn indices are encoded as $`\mathsf{Nat}`$ via $`0 := \mathsf{N}`$ and $`k+1 := \mathsf{S}\, k = \mathsf{C}\, \mathsf{N}\, k`$.

### Theorem 1 (All-Stages Disjointness of `nc5`)
At every stage $`d \ge 0`$ of strict CoC ($`\lambda C`$) and $`\lambda C^+`$, every term $`t`$ and type $`T`$ produced in any judgment $`\Gamma \vdash t : T`$ is in normal form, and the 5 `nc5` shapes are pairwise disjoint on all reachable subterms.

*Proof.* By induction on derivation height:
1. $`\square`$ (`Box`) has no type in $`\lambda C`$ or $`\lambda C^+`$: no rule derives $`\Gamma \vdash \square : T`$.
2. In every application $`\mathsf{App}\, a\, b`$ formed by the `App` rule (or preserved by substitution `h`), $`a`$ has a $`\Pi`$-type and $`b`$ has type $`A`$, so neither $`a`$ nor $`b`$ can ever be $`\square`$ ($`\mathsf{N}`$). Thus `App a b = C a b` always satisfies $`a \ne \mathsf{N}`$ and $`b \ne \mathsf{N}`$.
3. In every binder $`\mathsf{Bind}\, a\, b`$ formed by the `Pi`/`Lam` rule (`P1`), $`a = t_1`$ has type $`T_1 \in \{\star, \square\}`$, so $`a \ne \square`$ ($`\mathsf{N}`$). Thus `C a b` is always a `Cons` node, and `Bind a b = C (C a b) N` always has `x = Cons _ _` and `y = Nil`.
4. `Star = C N N` has `x = Nil, y = Nil`, `Var k = C N (C N k)` has `x = Nil, y = Cons _ _`, and `Box = N` is `Nil`.
The five `(root, x, y)` signatures are pairwise disjoint. $`\square`$

---

## 3. All-Stages ($`d \ge 0`$) Soundness of Automath $`\lambda = \Pi`$ (`Bind`) Unification

In `nc5`, $`\lambda x{:}A.\, b`$ and $`\Pi x{:}A.\, B`$ share the single constructor $`\mathsf{Bind}\, A\, b`$. Raw untyped binder erasure is **not** globally injective: a reachable raw collision already occurs at reference stage 2 (`d = 1` of the shifted worker), where the closed terms $`\lambda X{:}\star.\, X`$ (of type $`\Pi X{:}\star.\, \star`$) and $`\Pi X{:}\star.\, X`$ (of type $`\star`$) erase to the identical `nc5` tree $`\mathsf{Bind}\, \star\, (\mathsf{Var}\, 0)`$. However, `derive` never equates arbitrary untyped terms. We prove **typed-matcher injectivity** over all stages $`d \ge 0`$: a well-sorted binder can only be a product $`\Pi`$ (Lemma 1), at a common normal product type a binder subject must be a lambda $`\lambda`$ (Lemma 2), domains match as types, and neutral application spines match from their common head variable through arguments of identical domains (Lemma 3). Consequently, `Bind` unification never creates a false type equality, a false $`\beta`$-redex, or a misclassified type in either strict CoC ($`\lambda C`$) or $`\lambda C^+`$.

### Lemma 1 (No $`\lambda`$ is a Type or Sort)
In $`\lambda C`$ and $`\lambda C^+`$, for every derivable judgment $`\Gamma \vdash t : T`$, if $`T \in \{\star, \square\}`$, then $`t`$ is never a $`\lambda`$-abstraction.

*Proof.* Every $`\lambda`$-abstraction $`\lambda x{:}A.\, b`$ is assigned a $`\Pi`$-type $`\Pi x{:}A.\, B`$. Since $`\Pi x{:}A.\, B`$ is in weak head normal form and $`\star, \square`$ are distinct head forms, $`\Pi x{:}A.\, B \not\equiv_\beta \star`$ and $`\Pi x{:}A.\, B \not\equiv_\beta \square`$ by the Church-Rosser property. $`\square`$

### Lemma 2 (No $`\Pi`$ Has a $`\Pi`$-Type)
In $`\lambda C`$ and $`\lambda C^+`$, for every derivable judgment $`\Gamma \vdash t : T`$, if $`T`$ is a $`\Pi`$-type $`\Pi x{:}A.\, B`$, then $`t`$ is never a $`\Pi`$-type.

*Proof.* Every $`\Pi`$-term $`\Pi x{:}A.\, B`$ is assigned a sort $`s \in \{\star, \square\}`$ by the `Pi` formation rule. By the Church-Rosser property, $`s \not\equiv_\beta \Pi x{:}A.\, B`$. $`\square`$

### Lemma 3 (Typed-Matcher Injectivity: No False Type Equality in `eq`)
Let $`\lfloor e \rfloor`$ denote the `nc5` tree obtained by unifying $`\lambda`$ and $`\Pi`$ into $`\mathsf{Bind}`$. Let $`\Delta`$ be any valid context and let $`e_1, e_2`$ be normal terms well-typed in $`\Delta`$ such that either:
- **(Type Case):** each $`e_i`$ is either $`\square`$ or satisfies $`\Delta \vdash e_i : s_i`$ for some $`s_i \in \{\star, \square\}`$, OR
- **(Same-Type Case):** there is a single normal type $`T`$ with $`\Delta \vdash e_1 : T`$ and $`\Delta \vdash e_2 : T`$.

If $`\lfloor e_1 \rfloor = \lfloor e_2 \rfloor`$, then $`e_1 = e_2`$ identically (with identical $`\lambda`$ vs $`\Pi`$ tags at every node).

*Proof.* By structural induction on the common tree $`u = \lfloor e_1 \rfloor = \lfloor e_2 \rfloor`$:
- If $`u`$ is $`\square`$, $`\star`$, or $`\mathsf{Var}\, k`$, the tag is unique by Theorem 1, so $`e_1 = e_2`$.
- If $`u = \mathsf{Bind}\, d\, r`$, then $`e_1, e_2 \in \{\lambda, \Pi\}`$ with $`\lfloor \mathrm{dom}(e_1) \rfloor = \lfloor \mathrm{dom}(e_2) \rfloor = d`$ and $`\lfloor \mathrm{body}(e_1) \rfloor = \lfloor \mathrm{body}(e_2) \rfloor = r`$.
  - In the **Type Case**, by Lemma 1 neither $`e_1`$ nor $`e_2`$ can be $`\lambda`$, so both are $`\Pi`$.
  - In the **Same-Type Case** with $`\Delta \vdash e_1, e_2 : T`$:
    - If $`T \in \{\star, \square\}`$, by Lemma 1 neither is $`\lambda`$, so both are $`\Pi`$.
    - If $`T = \Pi x{:}D.\, R`$, by Lemma 2 neither is $`\Pi`$, so both are $`\lambda`$.
    - If $`T`$ is neutral (`Var` or `App`), neither $`\lambda`$ nor $`\Pi`$ can have type $`T`$ (contradiction).
  - Thus $`e_1`$ and $`e_2`$ have the **same** outer constructor ($`\lambda`$ or $`\Pi`$). Their domains both have sort types in $`\{\star, \square\}`$ (Type Case), so by IH $`\mathrm{dom}(e_1) = \mathrm{dom}(e_2) =: D`$. Extending to the common valid context $`\Delta' = (\Delta, x{:}D)`$:
    - If both are $`\Pi`$, their bodies are both in the Type Case under $`\Delta'`$, so by IH $`\mathrm{body}(e_1) = \mathrm{body}(e_2)`$.
    - If both are $`\lambda`$ of common type $`\Pi x{:}D.\, R`$, their bodies both have type $`R`$ under $`\Delta'`$ (Same-Type Case, or Type Case if $`R = \square`$ in $`\lambda C^+`$), so by IH $`\mathrm{body}(e_1) = \mathrm{body}(e_2)`$.
- If $`u = \mathsf{App}\, f\, a`$, then both $`e_1 = f_1\, a_1`$ and $`e_2 = f_2\, a_2`$ are normal neutral applications. Unrolling their application spines to their head variables, $`\lfloor f_1 \rfloor = \lfloor f_2 \rfloor`$ implies both start with the exact same head variable $`v_k`$ having type $`\Delta(k)`$ in $`\Delta`$ (Same-Type Case). Inducting along the spine: at each step $`h_1\, b_1`$ vs $`h_2\, b_2`$, since $`h_1 = h_2`$ have the same normal type $`\Pi x{:}D.\, R`$ in $`\Delta`$, both $`b_1`$ and $`b_2`$ have type $`D`$ in $`\Delta`$ (Same-Type Case), so by IH $`b_1 = b_2`$, and hence $`h_1\, b_1 = h_2\, b_2`$ have the same normal type $`R[x := b_1]`$. Thus $`e_1 = e_2`$. $`\square`$

### Theorem 2 (All-Stages Equivalence to Strict CoC and $`\lambda C^+`$, With Exact Stage Offset)
1. **Unshifted reference staging (`coc-exact-1283.blc`, `coc-exact-worker-1251.blc`):** Using empty base `r0 = (\G.\c.\w. w)`, at every stage $`d \ge 0`$ `derive` emits the exact same multiset of normal judgments as reference stage $`d`$ of strict CoC (`coc_derive(d, [])` in the reference kernel, empty at $`d = 0`$ and emitting the sort axiom $`\star : \square`$ at $`d = 1`$).
2. **One-stage-shifted staging (`coc-1213.blc`, `coc-1217.blc`, `coc-worker-1181.blc`, `coc-bp-1271.blc`, and $`\lambda C^+`$ variants `coc-lcp-1202.blc`, `coc-lcp-worker-1170.blc`):** Using `r0 = (\x. x)` with `base0 = [(\star : \square)]`, stage $`d = 0`$ directly emits the sort axiom $`\star : \square`$, corresponding to **reference stage 1**. By induction on $`d \ge 0`$, stage $`d`$ of the shifted strict worker emits the exact same multiset of normal judgments as **reference stage $`d + 1`$** of strict CoC (and stage $`d`$ of the shifted $`\lambda C^+`$ worker emits the exact same multiset as **reference stage $`d + 1`$** of $`\lambda C^+`$).

*Proof.* By induction on stage $`d \ge 0`$ (comparing shifted stage $`d`$ against reference stage $`d + 1`$, and unshifted stage $`d`$ against reference stage $`d`$):
1. **`do_ext` (`T1` dispatch):** `T1` is matched against $`\square`$ (`Nil`), $`\star`$ (`C N N`), $`\mathsf{Bind}\, A\, B`$ (`C (C A B) N`), and other (`Var`/`App`). Since $`T_1`$ is the type of $`t_1`$, either $`T_1 = \square`$ or $`\Gamma \vdash T_1 : s \in \{\star, \square\}`$ (or in $`\lambda C^+`$, $`T_1 = \Pi \vec{x}.\, \square`$ is a $`\Pi`$-type). By Lemma 1, $`T_1`$ is never a $`\lambda`$-abstraction, so `Bind A B` in `T1` is guaranteed to be $`\Pi x{:}A.\, B`$.
2. **Type equality (`eq A Tu`):** In `on`, $`A`$ is the domain of $`T_1 = \Pi x{:}A.\, B`$ (so $`\Gamma \vdash A : s_1 \in \{\star, \square\}`$) and $`T_u`$ is the type of $`u`$. In strict CoC ($`\lambda C`$), every $`T_u`$ is either $`\square`$ or well-sorted ($`\Gamma \vdash T_u : s_2 \in \{\star, \square\}`$), placing $`(A, T_u)`$ directly in the Type Case of Lemma 3. In the optional $`\lambda C^+`$ variant, an exceptional telescope $`T_u = \Pi \vec{x}.\, \square`$ ending in $`\square`$ can never match a well-sorted domain $`A`$ (since $`A`$ has no trailing $`\square`$ leaf at the end of a $`\Pi`$-spine, as $`\square`$ has no type in $`\lambda C^+`$), while all well-sorted $`T_u`$ remain in the Type Case. Hence by Lemma 3, `eq A Tu` succeeds if and only if $`A = T_u`$ literally.
3. **Substitution and $`\beta`$-reduction (`h V (C t1 u)` and `h V (C T1 u)`):**
   - Because `lift V 0 = V 0 = Var 0` and `lift V (m+1) = h vs (V m) = vs m = Var (m+1) = V (m+1)`, `lift V` is extensionally identical to `V` on all $`\mathsf{Nat}`$. By structural induction on any normal form $`e`$, `h V e = e`.
   - In `app_emit`, $`t_1 : \Pi x{:}A.\, B`$ and $`u : A`$ are normal. By Lemma 2, if $`t_1 = \mathsf{Bind}\, a\, b`$, then $`t_1`$ is guaranteed to be $`\lambda x{:}a.\, b`$ (never $`\Pi`$). Hence `h V (C t1 u)` computes the exact normal form of $`t_1\, u`$.
   - Likewise, $`T_1 = \mathsf{Bind}\, A\, B = \mathsf{C}\, (\mathsf{C}\, A\, B)\, \mathsf{N}`$ and $`u \ne \mathsf{N}`$ are normal, so `h V (C T1 u)` enters `app_br` with `ra = h V T1 = Bind A B` and `rb = h V u = u`, and evaluates `h (\n. n u (\_. V)) B = B[0 := u]`, computing the exact normal form of the substituted codomain type $`B[0 := u]`$.
4. **Dead-`Nil` safety in `app_br`:** Whenever `app_br` executes (`h f (App x y)`, `h V (C t1 u)`, or `h V (C T1 u)`), `ra = hf x` is either a well-typed term of $`\Pi`$-type or $`T_1 = \mathsf{Bind}\, A\, B`$. In neither case can `ra` be $`\square`$ ($`\mathsf{N}`$) or $`\star`$ ($`\mathsf{C}\, \mathsf{N}\, \mathsf{N}`$). Therefore `ra` is always `Cons rx ry`, and whenever `ry = Nil`, `ra` must be `Bind a b = Cons (Cons a b) Nil`, so `rx = Cons a b` is always `Cons`. Both dead `Nil` branches (`ra rb (...)` and `rx ry (...)`) are unreachable at every stage $`d \ge 0`$.
5. **Strict vs $`\lambda C^+`$ `ext_cb`:**
   - In strict CoC (`coc-1213.blc`, `coc-exact-1283.blc`), `T2 = Box` emits only `Pi t1 t2 : Box`. `T2 = Star` emits both `Pi t1 t2 : Star` and `Lam t1 t2 : Pi t1 Star`. Any other `T2` emits only `Lam t1 t2 : Pi t1 T2`. This matches the exact 4 rules of $`\lambda C`$.
   - In $`\lambda C^+`$ (`coc-lcp-1202.blc`), `T2 = Box` also emits `Lam t1 t2 : Pi t1 Box` (a kind-level macro). Because context extension (`do_ext`) still requires $`T_1 \in \{\star, \square\}`$, no context variable can ever have a superkind type $`\Pi \vec{x}{:}\vec{A}.\, \square`$ ($`|\vec{x}| \ge 1`$). Therefore every superkinded application immediately $`\beta`$-reduces, decreasing the superkind arity $`|\vec{x}|`$ by 1 without introducing new superkinded variables. Eliminating all superkind redexes terminates and produces a strict CoC term, which is strongly normalizing by Coquand and Huet (1988). $`\square`$

---

## 4. Exact Church Numeral Normal Form and Proof of `> D^5(99)`

### Theorem 3 (Strict Dominance over Loader's Number $`D_{\mathrm{Loader}}^5(99)`$)
1. **Closed canonical Church numeral:** For every $`n \ge 0`$, `coc-worker-1181` applied to $`C_n`$ normalizes under pure $`\beta`$-reduction to the exact canonical Church numeral $`C_{\delta_{\text{nc5}}(n)} = \lambda f.\,\lambda x.\, f^{\delta_{\text{nc5}}(n)} x`$ (BLC bit length $`5 \cdot \delta_{\text{nc5}}(n) + 6`$), with initial values:
   - $`n = 0`$ (reference stage 1): $`\delta_{\text{nc5}}(0) = 2`$ (verified directly: `0000011100111010` $`= C_2`$)
   - $`n = 1`$ (reference stage 2): $`\delta_{\text{nc5}}(1) = 19`$ ($`C_{19}`$)
   - $`n = 2`$ (reference stage 3): $`\delta_{\text{nc5}}(2) = 303`$ ($`C_{303}`$)
   - $`n = 3`$ (reference stage 4): $`\delta_{\text{nc5}}(3) = 17{,}545`$ (verified 1-for-1 against the independent distinct-`Lam`/`Pi` strict CoC kernel and PTS typechecker over all 960 strict CoC reference stage-4 judgments)
2. **Leaf-count dominance and one-stage shift:** The unified tree leaf counter `leaves = \t.\_. Y (\s.\u. u f (\x.\y.\z. s x (s y z))) t` satisfies for every term $`t`$:
   - $`\mathrm{leaves}_{\text{nc5}}(\square) = 1 = \mathrm{ast\_leaves}(\square)`$ (equality on `Box`, so pointwise strict inequality on all raw syntax does not hold)
   - $`\mathrm{leaves}_{\text{nc5}}(\star) = 2 > 1 = \mathrm{ast\_leaves}(\star)`$
   - $`\mathrm{leaves}_{\text{nc5}}(\mathsf{Var}\, k) = k + 3 > 1 = \mathrm{ast\_leaves}(\mathsf{Var}\, k)`$
   - $`\mathrm{leaves}_{\text{nc5}}(\mathsf{Bind}\, a\, b) = \mathrm{leaves}_{\text{nc5}}(a) + \mathrm{leaves}_{\text{nc5}}(b) + 1 > \mathrm{ast\_leaves}(a) + \mathrm{ast\_leaves}(b)`$
   - $`\mathrm{leaves}_{\text{nc5}}(\mathsf{App}\, a\, b) = \mathrm{leaves}_{\text{nc5}}(a) + \mathrm{leaves}_{\text{nc5}}(b) \ge \mathrm{ast\_leaves}(a) + \mathrm{ast\_leaves}(b)`$

   By Theorem 2.2, `r0 = (\x. x)` with `base0 = (\c. c (S N) N)` shifts stage $`n`$ of `coc-1213.blc` to emit the exact same multiset of strict CoC judgments as reference stage $`n + 1`$ of `coc-1490.blc` ($`\delta`$). Every stage $`n \ge 0`$ of the shifted worker is nonempty and contains the sort axiom $`\star : \square`$, whose subject $`\star`$ contributes a strict $`+1`$ excess ($`\mathrm{leaves}_{\text{nc5}}(\star) = 2 > 1 = \mathrm{ast\_leaves}(\star)`$) while every other emitted subject contributes $`\ge \mathrm{ast\_leaves}(t)`$. Hence for every $`n \ge 0`$:

   ```math
   \delta_{\text{nc5}}(n) > \delta(n+1) > \delta(n).
   ```

   The outer `two`-shared clock applies the worker 16 times to $`C_2`$, yielding the canonical Church numeral $`\lambda f.\,\lambda x.\, f^N x`$ of length $`5N + 6`$ with $`N = \delta_{\text{nc5}}^{16}(2)`$. By monotonicity, $`\delta_{\text{nc5}}^{16}(2) > \delta^{16}(2) > \delta^{15}(2) > D_{\mathrm{Loader}}^5(99)`$, cleanly transferring the published Loader bound $`D_{\mathrm{Loader}}^5(99) < \delta^{15}(2)`$ (`loader-translation.md`, `loader-accumulator.md`).
3. **Exact-same-NF witness (`coc-exact-1283.blc`):** Using `r0 = (\G.\c.\w. w)` and `leaves_exact`, `coc-exact-1283.blc` satisfies $`\delta_{\text{exact}}(n) = \delta(n)`$ identically for all $`n \ge 0`$ (`0, 1, 7, 97, 5304, ...`), so its full $`\beta`$-normal form is **literally bit-for-bit identical** to `coc-1490.blc`: $`C_{\delta^{16}(2)}`$. $`\square`$
