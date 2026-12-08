# A five-entry 1-Y seed above the short-BM4 diagonal

**Main result.** Set $`\Gamma=\Lambda+\varepsilon_0\cdot\omega`$. The native fixed seed $`Z=(1,3,2,4,3)`$ satisfies $`L_Z(n)>F_\Gamma(n)`$ for every natural $`n`$. Its first move creates $`n+1`$ copies of the same two-entry motif. Each motif supports a fresh $`\varepsilon_0`$ stage. The proof below specifies both limit conventions and accounts for the moves that establish the required clock. The new comparison is a reviewed paper result. [Independent review](clock.md) · [Executable checks](check.cjs)

Let $`L_s(n)`$ be the number of full-block 1-Y expansions from the finite word $`s`$ to the first empty word, using copy counts $`n,n+1,\ldots`$. Let $`T_0=1`$ and $`T_{j+1}=\omega^{T_j}`$. With the Cantor fundamental sequences below and $`\varepsilon_0[n]=T_{n+1}`$, the fixed five-entry seed satisfies

```math
L_{(1,3,2,3,5)}(n)>F_{\Lambda+\varepsilon_0}(n) \qquad(n\ge 0).
```


The four-entry seed $`(1,3,2,4)`$ satisfies $`L_{(1,3,2,4)}(n)>F_{\Lambda+T_n}(n)`$. Under the same five-entry convention it also gives the shifted comparison $`L_{(1,3,2,4)}(n+1)>F_{\Lambda+\varepsilon_0}(n)`$, proved below. Its unshifted diagonal uses the alternative $`\varepsilon_0[n]=T_n`$.

These are paper bounds for the number of moves in the actual pinned rule. The comparison at $`\Lambda`$ and the termination and locality theorems have compiled Lean proofs. The new hereditary induction and seed calculations below have independent mathematical review and executable checks. The extension at and above $`\Lambda+\omega`$ uses the explicit conventions below. [Underlying Lean theorem](../components.md#final) · [Pinned numerical hierarchy](../background/hierarchy.md) · [Pinned 1-Y evaluator](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/y1/engine.js)

## Encoding hereditary Cantor normal forms

Put $`G_0=F_\Lambda`$, the pinned numerical short-BM4 diagonal. Set $`G_{\alpha+1}(x)=G_\alpha^{x+1}(x)`$ and $`G_\lambda(x)=G_{\lambda[x]}(x)`$. Write $`F_{\Lambda+\alpha}=G_\alpha`$. Below $`\varepsilon_0`$, use hereditary Cantor normal forms with repeated terms for coefficients. For the last summand of a limit the rules are

```math
(\rho+\omega^{\beta+1})[k]=\rho+\omega^\beta(k+1),
\qquad
(\rho+\omega^\lambda)[k]=\rho+\omega^{\lambda[k]}.
```


Here $`\rho`$ denotes the preceding CNF terms. In particular $`\omega[k]=k+1`$, agreeing with the checked interface at $`\Lambda+\omega`$. Transfinite recursion gives totality and $`G_\alpha(x)>x`$ by induction on $`\alpha`$, since the base has this property and at least one iteration is taken. Also $`G_\alpha(0)=1`$ by induction, since $`G_0(0)=1`$. [Base totality](../components.md#bounds) · [Zero and inflation](../components.md#hierarchy)

Interpret a CNF as an ordered forest. Each top-level summand $`\omega^\beta`$ is one node whose children encode the summands of $`\beta`$. Read its nodes in preorder, labeling the top-level nodes 2, their children 3, and so on. Prefix this list by $`(1,3)`$ to form $`W_\alpha`$. For example $`W_0=(1,3)`$, $`W_2=(1,3,2,2)`$, $`W_\omega=(1,3,2,3)`$, and $`W_{\omega^\omega}=(1,3,2,3,4)`$.

* **Successor.** The tip of $`W_{\alpha+1}`$ is a 2. Its nearest smaller entry is the initial 1. Their difference is one. The row-zero full-block cut retains the stem and appends $`k`$ literal copies from that 1 to just before the tip. Thus $`E_k(W_{\alpha+1})=(W_\alpha)^{k+1}`$ with concatenation as the power.
* **Limit.** The tip of $`W_\lambda`$ is the last leaf of its final tree at depth label $`d\ge3`$. Its nearest smaller predecessor is its own parent with label $`d-1`$. The row-zero cut removes the leaf and copies the suffix starting at the parent $`k`$ additional times. If a final exponent is a successor, this parent and the children preceding the deleted leaf are precisely the code for the predecessor power, giving $`k+1`$ copies. If a final exponent is a limit, the same cut takes place inside its children, with the head of the surrounding tree preserved. Induction on nesting proves $`E_k(W_\lambda)=W_{\lambda[k]}`$. In particular $`W_{\lambda[i]}`$ is a literal prefix of $`W_{\lambda[k]}`$ whenever $`i\le k`$. This uses the explicit appended copies at a single cut and holds regardless of the later schedule. [Row-zero periodic copy and root criterion](../components.md#seeds)

## Paying for moves with a changing clock

For $`x\ge1`$ and $`t\ge2x+6`$, the run from $`W_\alpha`$ at clock $`t`$ takes more than $`G_\alpha(x)`$ moves and finishes at clock at least $`2G_\alpha(x)+6`$. All the words are positive and start with 1, so the published global 1-Y termination theorem applies to each actual run. [Termination and increasing-prefix laws](../components.md#game)

Proceed by transfinite induction on $`\alpha`$. For $`\alpha=0`$, the verified base estimate gives finish clock at least $`t+\max(G_0(x)+1,2G_0(x))`$, which suffices. The function called `paid` in the source is exactly this inequality. [Formal base estimate](../components.md#bounds)

For $`\alpha=\gamma+1`$ the first cut leaves $`t+1`$ independent copies of $`W_\gamma`$. The final copy runs first. Its initial 1 isolates it from any preceding copies, even when its later 1-Y expansions require higher extraction layers. Take $`x+1`$ copies in succession, carrying $`x_0=x`$, $`x_{i+1}=G_\gamma(x_i)`$. The induction hypothesis gives the entry clock for each next copy. The last of the $`x+1`$ alone takes more than $`x_{x+1}`$ moves and supplies the required finish clock. All remaining copies add moves. [Fresh-1 separation](../components.md#separatorresult)

For a limit $`\lambda`$ the first cut produces $`W_{\lambda[t]}`$. It has $`W_{\lambda[x]}`$ as a prefix. Every 1-Y cut preserves the input with its tip removed. The terminating run therefore reaches that exact prefix, at a clock at least $`t+1`$. Indeed the prefix persists while the word is longer, and a move removes at most one entry. The induction hypothesis there gives both estimates at $`G_{\lambda[x]}(x)=G_\lambda(x)`$. This uses no monotonicity of $`G_\alpha(x)`$ in its ordinal index or numerical argument. [Formal prefix-visit lemma](../components.md#runs)

## Two finite selectors and their ordinary starting clocks

For $`z=(1,3,2,4)`$ the root of its cut is the 2 in layer zero, row one. The 4 points at the 2 in row zero with difference 2. The 2 has row-one value 1 because its row-zero parent is the initial 1. In row one the difference from that 1 to the tip's 2 is one. The copied interval has width one. At every appended seam the row-zero parent is the preceding column, while the row-one value is copied from the root and equals 1. Reconstructing adds exactly one to the preceding bottom entry. Thus $`E_k(z)=(1,3,2,3,\ldots,k+2)=W_{T_k}`$, where the run of consecutive labels begins at 2 and has length $`k+1`$. For $`z'=(1,3,2,3,5)`$ the root is instead its penultimate 3, whose row-zero parent is the 2. The same two row differences and the same width-one seam give $`E_k(z')=W_{T_{k+1}}`$. The original penultimate 3 stays in the word at $`k=0`$. [Exact terminal seam law](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/03d794fc667b094a9d86a082beaf04c113cfd368/y1/engine.js#L211-L232)

For $`n\ge1`$ each selector leaves a chain $`W_{T_m}`$ at clock $`n+1`$, with $`m=n`$ or $`m=n+1`$ respectively. This chain has at least two nodes. Put $`Q=W_{T_m[n]}`$. Cutting the chain at $`n+1`$ yields $`Q`$ followed by one extra leaf $`b`$ whose label equals the last label of $`Q`$. Indeed cutting the final edge of this chain copies its penultimate node alone. The next cut, at $`n+2`$, retains $`Q`$ and appends $`n+2`$ copies of a suffix of length at least two. The nearest smaller target for $`b`$ lies strictly before the equal preceding label. Visits to $`Q`$ therefore occur at a clock of at least $`n+3+2(n+2)\ge2n+6`$. At that visit, the budget just proved gives strictly more than $`G_{T_m[n]}(n)=G_{T_m}(n)`$ moves. At $`n=0`$ the target equals 1 and each seed has length at least four. The one-entry maximum decrease per turn suffices.

For the shifted four-entry bound at $`n\ge1`$, its first move at clock $`n+1`$ selects $`W_{T_{n+1}}`$, exactly the chain selected by the five-entry seed at clock $`n`$. The following cut now has index $`n+2`$ and gives the same $`Q=W_{T_{n+1}[n]}`$ followed by **two** extra identical leaves. Cutting again keeps $`Q`$, the first extra leaf and at least two entries in each new copy. Thus $`Q`$ is visited with at least the same budget, and induction at argument $`n`$ proves the shifted result without assuming clock monotonicity. At zero use the same width argument.

## Playing the stronger seed by hand

Use a special first turn. Draw a hatch, then a chain of $`n+2`$ arrows, the first pointing at the hatch and each later arrow pointing at the preceding arrow. Increase the clock to $`n+1`$ and play the existing arrow, hatch and bar game. The shorter chain of $`n+1`$ arrows gives the four-entry seed. Each arrow stands for a CNF node and points to its parent, with top-level nodes pointing to the hatch. On erasing the last arrow, the suffix from its parent is exactly the copied interval in the corresponding numerical word. The hatch stands for $`(1,3)`$ and opens into the same triangle as before. Copies whose targets are exterior retain them, and targets inside a fresh copy rebind there. Therefore the chain, the later cards and the forests consume exactly one turn per 1-Y expansion, including the first setup turn and final deletion. [Existing graphical rules](../drawing/design.md)

## Repeating the entire epsilon stage

Call a header $`P`$ adequate for a total function $`f`$ if for all $`x\ge1`$ and $`t\ge2x+6`$, its actual duration from $`t`$ exceeds $`f(x)`$ and its finish clock is at least $`2f(x)+6`$. Require also that $`P`$ begins with 1 and has no other 1. The preceding transfinite induction works with $`P`$ in place of $`(1,3)`$ and $`f`$ in place of $`F_\Lambda`$, provided $`f(x)>x`$. Write $`W^P_\alpha`$ for $`P`$ followed by the same preorder labels. Every terminal 2 still sees the unique 1. Every deeper leaf still sees its own tree parent. Thus $`W^P_\alpha`$ is adequate for the function at $`\alpha`$ in the hereditary hierarchy built over $`f`$.

Put $`B_r=(1,3)(2,4)^r`$, with concatenation as the power. For any such $`P`$, $`D(P)=P(2,4)`$ satisfies $`E_t(D(P))=W^P_{T_t}`$. The 2 has row-zero parent the unique initial 1 and row-one value 1. The immediately following 4 has row-zero parent this 2, row-one value 2 and row-one parent this same column. The earlier width-one reconstruction therefore applies to every allowed $`P`$. At a clock $`t\ge2x+6`$ the chain $`W^P_{T_t}`$ has $`W^P_{T_{x+1}}`$ as a prefix. The terminating run visits this prefix and starts its remaining descent with the full required clock. Consequently $`D(P)`$ is adequate for $`x\mapsto G^f_{T_{x+1}}(x)`$, where $`G^f`$ is the Cantor hierarchy with $`G^f_0=f`$.

For clarity define the functions $`H_{r,\alpha}`$ for $`r\ge0`$ and $`0\le\alpha<\varepsilon_0`$ by $`H_{0,0}=F_\Lambda`$, the displayed successor and CNF limit recursion in the second coordinate, and $`H_{r+1,0}(x)=H_{r,T_{x+1}}(x)`$. Induction on $`r`$ using $`D`$ proves $`B_r`$ adequate for $`H_{r,0}`$, and $`W^{B_r}_\alpha`$ adequate for $`H_{r,\alpha}`$. Every $`H_{r,\alpha}(0)=1`$. In ordinal notation these are $`F_{\Lambda+\varepsilon_0 r+\alpha}`$ under

```math
(\Lambda+\varepsilon_0(r+1))[x]=\Lambda+\varepsilon_0r+T_{x+1},
\qquad (\Lambda+\varepsilon_0\cdot\omega)[x]=\Lambda+\varepsilon_0(x+1).
```


At ordinary starting clock $`n`$, the terminal 3 of $`Z=(1,3,2,4,3)`$ chooses its nearest smaller entry, the 2. The row-zero difference is one, so the literal move gives $`B_{n+1}`$. The next cut at clock $`n+1`$ selects $`W^{B_n}_{T_{n+1}}`$. For $`n\ge1`$ put $`Q=W^{B_n}_{T_{n+1}[n]}`$. The cut at clock $`n+2`$ gives $`Q`$ followed by two extra leaves identical to its last leaf. The next cut at $`n+3`$ keeps $`Q`$ and the first extra leaf and appends $`n+3`$ copies of an interval of length at least two. At first visit to $`Q`$ the clock is consequently at least $`n+4+1+2(n+3)\ge2n+6`$. Its residual duration exceeds $`H_{n,T_{n+1}[n]}(n)=H_{n,T_{n+1}}(n)=H_{n+1,0}(n)=F_\Gamma(n)`$. At zero the hierarchy value is 1 and the starting word has length five. This proves the main result.

**Graphical form for $`Z`$.** At its first turn put down a hatch followed by $`n+1`$ marked tokens, each linked to that hatch. A marked token at the right edge, on a turn with clock $`k`$, turns into a chain of $`k+1`$ arrows. The first arrow points to that token's hatch, and every subsequent arrow points to the preceding arrow. In all other respects use the existing arrow, hatch and bar rules. A marked token represents the pair $`(2,4)`$ in its header. Copying a hatch makes each mark copied with it link to the fresh hatch, just as for ordinary arrow targets. The first turn implements the exact creation of $`B_{n+1}`$, and the marked-token rule implements $`D(P)\mapsto W^P_{T_k}`$. The remaining turns follow the hereditary and forest correspondences above. Run `python3 -IB play.py` for a three-turn trace at clock 1. The independent script `python3 -IB check_game.py` compares 54 graphical moves against numerical 1-Y, covering fresh hatch links in copied marks and deletion of a forest beside a waiting mark. [Playable graphical interpreter](play.py) · [Differential check](check_game.py)

The baseline catalogue already discusses the analogous ordinal role of $`(1,2,4)`$ below the short-BM4 diagonal. The fixed above-diagonal inequality and its conventions are the claims proved here. No historical priority or maximal ordinal calibration is asserted. Neither the selectors nor the 1-Y analysis produces a binary TM state count. [Yukito's 2020 article](https://googology.fandom.com/ja/wiki/ユーザーブログ:ゆきと/Y数列) · [Earlier research on the shared prefix](../background/history.md)

Run `node check.cjs` in this directory. The checker generates all 1,204 nonzero hereditary CNFs of up to nine nodes independently of the 1-Y evaluator. At indices zero through four it compares all 6,020 resulting words with the bundled implementation, including 2,872 consecutive prefix checks. It verifies 50 single-stage selector expansions, 48 same-clock warmups and 24 shifted warmups through input 24. The repeated-stage suite checks 30 ramps and 1,680 hereditary cuts over bases $`B_0`$ through $`B_4`$, the first two moves from $`Z`$ at 25 clocks, and the later clock reserve at all 24 positive inputs. The all-input conclusion uses the induction above. [Reproduction script](check.cjs)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
