# Independent proof for the five-entry 1-Y seed (1,3,2,4,3)

Let $`Z=(1,3,2,4,3)`$. Start the published full-block 1-Y game at clock $`n`$, increase the clock by one per expansion and count turns to the first empty word. Its duration strictly exceeds $`F_{\Lambda+\varepsilon_0\cdot\omega}(n)`$ for every natural $`n`$ under the explicit conventions below. This is a paper-level extension of the short-BM4 quantitative theorem. It uses the existing global 1-Y termination result. [Underlying quantitative bound](../components.md#bounds) · [Published rule and project build status](../README.md)

## Which numerical function is being compared

Set $`H_0=F_\Lambda`$, the pinned short-BM4 base. For an inflationary total base $`f`$, define $`G^f_0=f`$ and $`G^f_{\delta+1}(x)=(G^f_\delta)^{x+1}(x)`$, where the superscript denotes iteration. At a nonzero limit $`\delta<\varepsilon_0`$, put $`G^f_\delta(x)=G^f_{\delta[x]}(x)`$. Use hereditary Cantor normal form with repeated summands for finite coefficients. In its final summand, replace $`\omega^{\beta+1}`$ by $`x+1`$ copies of $`\omega^\beta`$, or replace $`\omega^\lambda`$ by $`\omega^{\lambda[x]}`$ when $`\lambda`$ is limit. Keep the earlier summands. Let $`T_0=1`$ and $`T_{j+1}=\omega^{T_j}`$. Define

```math
H_{r+1}(x)=G^{H_r}_{T_{x+1}}(x),\qquad J(x)=H_{x+1}(x).
```


Here $`J`$ is the stated $`F_{\Lambda+\varepsilon_0\cdot\omega}`$. The $`r`$-th block starts at $`\Lambda+\varepsilon_0 r`$, each new block limit selects offset $`T_{x+1}`$ in the preceding block, and the final limit selects block $`x+1`$. In particular, $`G^{H_0}_\omega`$ agrees with the published $`x+1`$ convention at $`\Lambda+\omega`$. Totality and inflation after each base lift follow by ordinary recursion on finite hereditary Cantor terms ordered by their ordinals and then induction on $`r`$. This specifies the extrapolation beyond the pinned numerical hierarchy. [Pinned conventions](../background/hierarchy.md)

## Replacing the base word

A guard $`P`$ is any finite word beginning with its only 1 and containing positive entries. Say that $`P`$ pays for $`f`$ if, for $`x\ge1`$ and every $`t\ge2x+6`$, the run of $`P`$ started at clock $`t`$ takes more than $`f(x)`$ turns and finishes at a clock at least $`2f(x)+6`$. The published quantitative base gives this for $`P=(1,3)`$ and $`f=H_0`$.

For a hereditary Cantor term $`\delta`$, regard its list of exponents as the children of a virtual root and apply the same convention recursively within each exponent. Append the preorder list of node depths plus one to $`P`$, counting children of the virtual root at depth one. Call the result $`W^P_\delta`$. Thus $`W^P_0=P`$ and $`W^P_{T_j}=P(2,3,\ldots,j+2)`$.

* A final leaf at depth one gives a terminal 2. Its nearest smaller entry is the initial 1. The row-zero difference is one, so cutting $`W^P_{\beta+1}`$ at $`k`$ gives $`k+1`$ separate copies of $`W^P_\beta`$.
* At deeper final leaves the nearest smaller entry is the leaf's parent. Every intervening node is a descendant of that parent and has greater or equal depth to the tip. The numerical difference is one. The retained suffix from the parent is its preorder subtree with the last leaf removed. Cloning this suffix $`k`$ extra times replaces the rightmost successor power by its $`k+1`$ smaller summands at its precise nesting depth. This is exactly $`W^P_{\delta[k]}`$.

Both statements rely only on the published difference-one cut and require no special upper bound on the entries of $`P`$. Earlier legal jobs concatenate independently. [Bottom-row copying](../components.md#seeds) · [Separation](../components.md#separatorresult)

Transfinite induction gives a paid bound for $`W^P_\delta`$ relative to $`G^f_\delta`$. At successors, spend $`x+1`$ of the available $`t+1`$ independent jobs. Each one's outgoing clock funds the next input. The last job supplies the strict duration bound, and its exit supplies the next clock bound. At limits, $`W^P_{\delta[x]}`$ is a prefix of $`W^P_{\delta[t]}`$ because both moves repeat the identical literal suffix. A terminating descent reaches this prefix exactly, since each step preserves its entire stem and can shorten its length by at most one. Apply the induction hypothesis at that later clock. These arguments use no monotonicity of $`G^f_\delta`$ across ordinal levels or across inputs. [Prefix-visit lemma](../components.md#runs) · [Positive-input clock estimate](../components.md#clock)

## Iterating ε₀ blocks inside the same native evaluator

Let $`D(P)=P(2,4)`$. The new terminal 4 has as row-zero parent the immediately preceding 2. This 2 has as parent the guard's unique 1. Thus at row one the terminal and its prospective parent have values 2 and 1, respectively. The 2-column is the allowed immediate row-one parent, so the unique difference-one cut is at layer zero, row one, with span one. Every appended column has row-one value 1 from the root and row-zero parent equal to the preceding column. The reconstructed bottom values therefore increase by one from 2. For every $`k`$, including zero,

```math
E_k(D(P))=P(2,3,\ldots,k+2)=W^P_{T_k}.
```


The same calculation applies after an increasing chain ending in $`m`$: replacing a final $`m+2`$ produces the next $`k`$ consecutive values starting at $`m+1`$, provided the preceding $`m`$ has row-one value 1. [Seam parents](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/formalization/OneY/TerminalCopyNumeric.lean) · [Above-cut value and recurrence](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/formalization/OneY/TerminalCopyReconstruction.lean)

At a paid starting clock $`t\ge2x+6`$, $`W^P_{T_{x+1}}`$ is a prefix of $`W^P_{T_t}`$. Its visit is late enough for the hereditary bound just proved. Hence $`D(P)`$ pays for $`x\mapsto G^f_{T_{x+1}}(x)`$. In particular $`B_r=(1,3)(2,4)^r`$ pays for $`H_r`$ for all finite $`r`$, by induction. Here powers of a word indicate concatenation.

## The fixed seed reaches the right block on the same input

At clock $`n`$, the native root of $`Z`$ is its 2 at row zero. Its final 3 duplicates the suffix $`(2,4)`$ exactly $`n`$ additional times, leaving $`B_{n+1}`$. At clock $`n+1`$ the last pair of $`B_{n+1}`$ performs the span-one ramp above. The resulting board at clock $`n+2`$ is $`W^{B_n}_{T_{n+1}}`$.

For $`n\ge1`$, set $`Q=W^{B_n}_{T_{n+1}[n]}`$. The terminal deepest leaf of the chain lies immediately after its parent. At index $`n`$ the result would be $`Q`$. At the actual index $`n+2`$ there are exactly two additional copies of the same final leaf. The fourth cut, at $`n+3`$, removes one of them, retains $`Q`$ and the other leaf, and appends $`n+3`$ copies of a suffix of length at least two. Indeed, the new tip's immediately preceding entry was its equal, while its parent must be strictly smaller. At clock $`n+4`$, there are at least $`1+2(n+3)`$ entries beyond $`Q`$. The first visit to $`Q`$ is therefore at a clock of at least $`n+4+1+2(n+3)\ge2n+6`$. Its paid bound gives more than

```math
G^{H_n}_{T_{n+1}[n]}(n)=G^{H_n}_{T_{n+1}}(n)=H_{n+1}(n)=J(n)
```


remaining moves. This proves the strict inequality for the original clock. For $`n=0`$, $`H_0(0)=1`$ and onefold iteration at zero preserves the value 1 through every successor and limit. Thus $`J(0)=1`$. The five entries of $`Z`$ require at least five moves because the word loses at most one entry per move. [Base evaluation at zero](../components.md#hierarchy)

## Check and status

Run `node check-clock.cjs` in this directory. The full-block evaluator matched all 270 ramp cases, including checks of the root address, copy parents and row-one values. It also passed 50 longer-prefix tests and 60 mixed-job separation cuts. It selected the right first state of $`Z`$ for $`0\le n\le16`$, and all 16 positive inputs met the explicit same-input buffer. The sibling proof independently enumerates small hereditary Cantor terms. [Audit checks](check-clock.cjs) · [Independent hereditary checks](check.cjs)

The universal arguments above are mathematical proofs. The new base changes, selector and target $`J`$ have not been formally verified in Lean. The strength claim is a pointwise move-count inequality for one explicit hierarchy over the chosen short-BM4 base. The argument supplies neither a new well-ordering strength for the full 1-Y system nor historical priority for the seed. [Earlier historical work](../background/history.md)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
