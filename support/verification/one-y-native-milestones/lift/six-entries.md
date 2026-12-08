# Six native entries exceed the BM4 limit multiplied by epsilon-zero

Let $`V=(1,2,2,5,3,5)`$. Under the short-BM4 and Cantor conventions specified below, the ordinary increasing-clock run satisfies

```math
L_V(n)>F_{\Lambda\cdot\varepsilon_0}(n)\qquad(n\in\mathbb N).
```


This is a reviewed paper corollary of the uniform header lift for the literal full-block 1-Y rule. One copy of the motif $`(2,5)`$ realizes an entire short-BM4 stage. A tree after that motif controls how many times to compose the stage, recursively. The proof counts expansions through the first empty word. [Independent review of this corollary](../cover/ancestry.md#six-entry-corollary) · [Uniform BM4 lift and its proof status](header.md) · [Hereditary Cantor encoding](../higher/five-entries.md)

## What the comparison function means

Let $`R`$ be the short-BM4 diagonal operation on functions from the uniform lift theorem. Define operations $`\Psi_\alpha`$ for $`\alpha<\varepsilon_0`$ by

```math
\Psi_0(f)=R(f),\qquad
\Psi_{\alpha+1}(f)(x)=\big(\Psi_\alpha^{\,x+1}(f)\big)(x),
\qquad
\Psi_\lambda(f)(x)=\Psi_{\lambda[x]}(f)(x).
```


The superscript composes an operation on **functions** $`x+1`$ times before its result is evaluated at $`x`$. This distinction lets a copied motif perform a whole new BM4 stage. Use the hereditary CNF rules $`(\rho+\omega^{\beta+1})[x]=\rho+\omega^\beta(x+1)`$ and $`(\rho+\omega^\lambda)[x]=\rho+\omega^{\lambda[x]}`$. Each operation preserves the properties $`f(0)=1`$ and $`f(x)>x`$ for the functions used in the proof: the base lift has both properties, and composition and diagonal evaluation preserve them.

For an explicit ordinal interpretation, take $`s(x)=x+1`$. Represent a coefficient $`\delta<\varepsilon_0`$ in hereditary CNF as $`\omega^{\alpha_1}+\cdots+\omega^{\alpha_m}`$, with the exponents in weakly decreasing order. Starting at $`s`$, apply the operations $`\Psi_{\alpha_1},\ldots,\Psi_{\alpha_m}`$ in that order. The resulting function is the specified $`F_{\Lambda\cdot\delta}`$. An appended final coefficient 1 invokes the ordinary BM4 hierarchy over the previous function, via $`R`$. At a limit coefficient, the two displayed CNF rules replace the last summand or its limit exponent. Preceding terms stay in place. In particular $`F_{\Lambda}=R(s)`$ is exactly the published base, and $`F_{\Lambda\cdot\omega^\alpha}=\Psi_\alpha(s)`$. At the endpoint put $`T_0=1`$, $`T_{j+1}=\omega^{T_j}`$ and $`(\Lambda\cdot\varepsilon_0)[n]=\Lambda\cdot T_{n+1}`$. These conventions use ordinal multiplication with $`\Lambda`$ as the **left** factor.

## Realizing operations on headers

Let $`M_\alpha`$ consist of $`(2,5)`$ followed by the hereditary CNF forest of $`\alpha`$ in preorder, with top-level labels 3, their children 4, and so on. Thus $`M_0=(2,5)`$, $`M_1=(2,5,3)`$ and $`M_\omega=(2,5,3,4)`$. We prove by transfinite induction uniformly over all adequate header/function pairs $`(P,f)`$ that $`P M_\alpha`$ is adequate for $`\Psi_\alpha(f)`$. Adequacy means that entry at $`t\ge2x+6`$ with $`x\ge1`$ spends more than the claimed value in physical moves and leaves clock at least twice that value plus six. Every constructed header still has a unique initial 1.

* For zero this is the uniform $`D(P)=P(2,5)`$ theorem.
* At a successor the terminal 3 sees the motif's 2 as its nearest smaller entry. The row-zero difference is one. The cut at $`t`$ gives $`P(M_\alpha)^{t+1}`$ with concatenation as the power. It contains $`P(M_\alpha)^{x+1}`$ as a prefix. The actual terminating 1-Y run visits that prefix at a clock at least $`2x+6`$. Applying the induction hypothesis repeatedly, now to the function and header produced by the previous application, proves this prefix adequate for $`\Psi_\alpha^{x+1}(f)`$. This supplies the required duration and exit clock at argument $`x`$.
* At a limit the terminal leaf points to its preorder parent, with difference one. The cut at $`t`$ yields $`PM_{\lambda[t]}`$ and $`PM_{\lambda[x]}`$ is a literal prefix. The same prefix visit and the induction hypothesis at $`\lambda[x]`$ give both inequalities. At every stage 1-Y termination guarantees the prefix visit.

The initial header $`P=(1,2)`$ is adequate for $`s(x)=x+1`$: its first move gives $`t+1`$ bare ones, so it spends exactly $`t+2`$ moves and leaves at $`2t+2`$. [Underlying prefix-visit theorem](../components.md#runs) · [Row-zero copy law](../components.md#seeds)

## The six-entry selector and clock

The first move at $`n`$ gives $`PM_{T_n}`$. Indeed the final 5 points to the preceding 3, with row-zero difference two. That 3 points to the motif's 2, with difference one. In row one the terminal 5's value is 2 and the preceding 3's value is 1. This gives the layer-zero, row-one difference-one root at the 3. The copy span is one. Its row-one value is always 1 and its bottom parent always the preceding column, so the new bottom digits increase by one per copy. The original 3 and those digits are precisely the chain $`3,4,\ldots,n+3`$, coding $`T_n`$.

If $`n\ge1`$ then $`T_n`$ is a limit and its chain has at least two nodes. Set $`Q=P M_{T_n[n]}`$. At clock $`n+1`$ the next cut gives $`Q`$ followed by one extra copy of its final node label $`b`$. The two adjacent final labels are equal. The next cut at $`n+2`$ therefore retains $`Q`$ and appends $`n+2`$ copies of a suffix of length at least two: the nearest smaller parent cannot be the immediately preceding equal label. This includes $`b=3`$, whose nearest smaller parent is the motif's 2. Each physical cut removes at most one entry. At the eventual visit to $`Q`$ the clock is at least $`n+3+2(n+2)\ge2n+6`$. The proven adequacy at $`T_n[n]`$ now yields strictly more than

```math
\Psi_{T_n[n]}(s)(n)=\Psi_{T_n}(s)(n)=F_{\Lambda\cdot T_{n+1}}(n)=F_{\Lambda\cdot\varepsilon_0}(n)
```


real moves. At $`n=0`$ the right side is 1, because every relevant operation preserves the value 1 at zero. The starting length is six and a cut reduces length by at most one.

The saved checker compares 2,985 motif cuts, covering 199 nonzero hereditary forms and three substantially different headers, against the pinned BigInt 1-Y evaluator. It tests 31 selector expansions, every positive-input clock reserve up to 30 and all 31 exact runs from the base header. Run `node check-epsilon.cjs` here. This six-entry lifting argument has a paper proof. The earlier core BM4/1-Y results and the arbitrary-copy lemma supply its formalized dependencies. [Reproduction](check-epsilon.cjs) · [Underlying proof and build links](header.md)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
