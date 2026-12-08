# Comparison with two named period detectors

Assume ZFC + I2. Let $`T_3`$ and $`T_4`$ be the **complete blank-start runtimes** of hzyhhzy’s 15-state ternary and 10-state four-symbol first-row period-32 detectors, respectively. Then $`F_1(2)>\max(T_3,T_4)`$. Each transition, including the move into halt, costs one unit. The proof uses the following specific donor tables.

| Detector | SHA-256 of the original transition file | Start / halt | Terminal instruction |
|---|---|---|---|
| [15 × 3](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-15x3/transitions.txt) | `2edb5ef848759bc8770706e6753983cc47e1283f901d83884674ec26ee63973c` | 1 / 0 | 10 on 0 writes 1 and moves right |
| [10 × 4](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-10x4/transitions.txt) | `6dd0ae641f74bf6239785f7156c73491bf01b133b7e6b91d779977c76ed1e448` | 1 / 0 | 5 on 0 writes physical 3 and moves right |

## An upper bound on either stopping time

Write $`q(a)`$ for the first **order** with first-row period $`2^a`$. Put $`Q=q(5)`$, $`U=2^Q`$, $`V=2U`$. The row-5 column-8 zero test detects the row-1 column-16 zero threshold. Each detector searches for the first nonzero. In the ternary program the first root $`K=4`$ gives zero and the last root is $`K=U/2`$, with operands $`3K-5,3K-7`$ and spare of length $`3K-5`$. Its lift uses width $`4K=V`$. The four-symbol seed tests width 16, giving zero. Its final operands are $`U-5,U-7`$, with spare $`U-6`$. The finite arithmetic hypotheses and I3 termination hypotheses of these two detector proofs hold under I2. [Detector identity](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-27/proof.md) · [Ternary construction](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-15x3/proof.md) · [Four-symbol construction](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-10x4/proof.md)

In the native recursion $`p<V`$, and positive-left calls have $`2\le q\le V+1`$. The quantity $`(p,C+1-q)`$ decreases lexicographically along a branch, taking $`C`$ to be the least power of two at least $`q-1`$. The $`q+1`$ call decreases the second component at fixed $`C`$, and its result $`z<p`$ becomes the left operand of the next call. A zero-left call is terminal, including $`Z(0,1)`$ when $`p=1`$. Counting possible labels therefore bounds simultaneous saved frames by $`(V+1)^2`$.

Count the whole interval containing the head and every marked cell, including internal gaps. Each saved argument including its separator uses at most $`V+2`$ cells, even for an empty payload. During a copy, after $`j`$ transfers the four runs have lengths $`j+e`$, $`s-j`$, $`L+1`$ and $`u+j`$, where $`e`$ is the seed. With guards, interfaces and bounded exit probes, they fit within $`2s+L+u+12`$. For a recursive push $`s=p-1,L=q-1,u=0,e=1`$. Marker counting only recolors the active field. During the destructive return scan charge the released operand until the head reaches the pending frame. Delimiters of empty saved frames were already charged, and the bottom spare is nonempty. Consequently the suffix and spare use at most $`((V+1)^2+1)(V+2)`$ cells, and $`8(V+4)+12`$ more cover live operands, copying, selector and the just-erased pair. During bootstrap or retry there are no waiting ancestors. The preparatory copies including the old spare fit in $`4V+20`$. These bounds include motion through the final halt and are at most $`S=32(V+10)^3`$. For $`V\ge64`$ this gives $`S<64V^3=512U^3`$. [Ternary tape layouts](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-15x3/proof.md) · [Four-symbol tape layouts](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/busy-beaver/q5-10x4/proof.md)

A deterministic halting computation cannot visit the same working configuration twice up to translation. The remaining time to halt would be the same at both visits. Normalize the left endpoint of the occupied interval to zero, include the head and control, and use the larger alphabet and working-state count. There are at most $`15\sum_{s=1}^S s4^s<15S4^{S+1}<2^{3S}`$ such configurations. Each move has a working predecessor. Hence

```math
\max(T_3,T_4)<2^{1536\,2^{3Q}}.
```


## A lower bound on Qi’s integer

Use the I3 embedding $`j`$ supplied by I2. Enumerate the generated critical points in increasing order $`\gamma_0,\gamma_1,\ldots`$. Write $`K_i`$ for the index of $`\kappa_i=j^{\circ i}(\gamma_0)`$, so it counts the generated points strictly below $`\kappa_i`$. Ordinary composition adds no critical points to the application algebra. Let $`e_1=j`$, $`e_{i+1}=j(e_i)`$ by Laver application and define $`A_i(y)`$ as the index of $`e_i(\gamma_y)`$. Each $`A_i`$ is strictly increasing. Under the finite-algebra interpretation the row of Qi’s round $`i`$ represents $`e_i`$. Its value at column $`2^y`$ first becomes nonzero at order $`A_i(y)+1`$, since the corresponding critical point is $`e_i(\gamma_y)`$ and equality to the cut still gives zero. If $`y_i`$ is the exponent after round $`i`$, then $`y_i=A_i(y_{i-1})-1`$. [Qi’s finite-algebra convention](https://arxiv.org/html/2501.06733v5#S4.Thmlemma1) · [Dougherty and Jech on finite quotients](https://arxiv.org/pdf/math/9209202) · [Generated critical points](https://arxiv.org/pdf/math/9205202#page=2)

We have $`A_1(x)=q(x+1)-1`$. From the orders of the first four periods one obtains $`K_0=0,K_1=1,K_2=2,K_3=4,K_4=Q-1`$. The tail critical sequence of $`e_i`$ gives $`A_i(K_t)=K_{t+1}`$ when $`t\ge i-1`$. At input two the first round has residues $`0,0,0,16`$ at orders 2 through 5. The second has residues $`0,0,0,0,64`$ at orders 3 through 7. Thus $`y_1=3`$, $`y_2=5=K_3+1`$, and $`y_3=A_3(K_3+1)-1\ge K_4=Q-1`$. The first orders for periods $`2,4,8,16`$ are $`2,3,5,9`$, so $`Q\ge10`$. These finite calculations can be rerun with `python3 -IB finite.py`. [Forward finite tables](finite.py) · [Tail critical sequences](https://arxiv.org/pdf/math/9205202#page=3)

At round 3 the surplus over $`K_3`$ is at least $`B=Q-5`$. Whenever $`y_i\ge K_i+b`$ for $`b>0`$, strict increase and the tail identity give $`y_{i+1}\ge K_{i+1}+b-1`$. Applying this $`B`$ times and then executing one further round gives $`y_k\ge K_k-1`$ at $`k=3+B+1=Q-1`$. Any further round can lower the exponent by at most one because $`A_i`$ is an increasing map of naturals. Thus the final counter, which starts at one, satisfies $`F_1(2)\ge 1+k+y_k\ge K_k+k`$.

For the size of $`K_k`$ apply Dougherty’s Lemmas 2 and 3. In his zero-based notation $`j^{[0]}=j`$, take $`b_0=j^{[2]}`$ and $`b_{m+1}=j^{[3]}(b_m)`$. Their critical sequences begin $`\kappa_2\mapsto\kappa_{3+m}\mapsto\kappa_{4+m}`$. The first $`n`$ embeddings share a critical point and their consecutive images end at $`\kappa_{n+3}`$. Apply Lemma 3 with $`j^{[1]}`$ to get a chain of length $`2^n`$ one critical point lower, and again with $`j`$ to get length $`2^{2^n}`$ at the bottom. Lemma 2 gives at least $`2^{2^{2^n}}`$ distinct critical points below that endpoint. Hence $`K_{n+3}\ge2^{2^{2^n}}`$. [Dougherty, Lemmas 2 and 3, printed p. 4](https://arxiv.org/pdf/math/9205202#page=4)

Put $`n=Q-4`$. For $`Q\ge10`$ we have $`2^{Q-4}>3Q+11`$, starting at $`64>41`$ and preserved by doubling. Since $`2^{11}>1536`$,

```math
F_1(2)\ge K_{Q-1}+Q-1>2^{2^{2^{Q-4}}}>2^{1536\,2^{3Q}}>\max(T_3,T_4).
```


Original exposition by maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Machine and source credits](README.md#table-identities-and-attribution)
