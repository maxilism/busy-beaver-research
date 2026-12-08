# The four-entry 1-Y seed and the clock used to evaluate it

Yukito published the increasing-input evaluation rule for 1-Y in 2020. Gomen1985 tabulated the exact seed $`(1,3,2,3)`$ by April 2022. SuzukaFox subsequently listed its correspondence to a transfinite Bashicu matrix. These records establish precedent for the seed, its clock and a proposed strength correspondence. The specific finite inequality under review counts moves from that seed and compares them with the published short-BM4 numerical hierarchy at the same input. I found no earlier source stating that pointwise inequality for every input at least 2. This search establishes no claim of priority.

## Yukito's clock

For a finite word $`a`$, write $`E_n(a)`$ for expansion with natural index $`n`$. Yukito gives the empty word value $`Y(())[n]=n`$ and the recursion $`Y(a)[n]=Y(E_n(a))[n+1]`$. An additional rule for the symbolic limit $`(1,\omega)`$ acts at the current index. All words reached from the four-entry natural-number seed here remain finite natural-number words. On any such terminating run, induction on its length gives the exact identity

```math
 Y(a)[n] = n + L_a(n),
```

where $`L_a(n)`$ counts expansions through the first encounter with the empty word. In particular, the empty word takes zero moves. The proposed strict comparison for $`L_U(n)`$ would imply $`Y(U)[n]>n+F_{\Lambda+\omega}(n)`$. Yukito's article, dated 22 July 2020 and subsequently edited, also gives approximate Hardy-hierarchy correspondences, including one between $`Y(1,3)`$ and BMS. Those statements leave the finite same-input comparison open. [Yukito's Japanese definition and comparison table](https://googology.fandom.com/ja/wiki/ユーザーブログ:ゆきと/Y数列)

## The numerical index in Naruyoko's implementation

The script uploaded on 31 August 2020 UTC identifies its version as the 27 July implementation. Its `expand` function uses the supplied index itself for the number of additional blocks. The 2020 file and its 17 May 2023 revision have identical bytes. The SHA-256 is `01cb3a93c4e2760ba68bf0f9f8cc125c2e7cad014b4e142405fe5db207119ba9` for both 18,389-byte files. [2020 implementation](https://github.com/Naruyoko/YNySequence/blob/6339b1908c1f89e5048840738414dd349506f7cc/script.js#L175-L226) · [2023 implementation](https://github.com/Naruyoko/YNySequence/blob/2de13970b9ac818c935577b8284c41dec01f0039/script.js#L175-L226)

I ran the 2020 script on the following 90 cases. Let $`S_j`$ be the word beginning $`(1,3)`$ followed by $`j`$ copies of 2, and let $`U=(1,3,2,3)`$. For each (0\leq k\leq8), its output from $`(1,3)`$ was the word of successive powers of two from $`1`$ through $`2^k`$. Its output from $`U`$ was $`S_{k+1}`$. For each such $`k`$ and each (1\leq j\leq8), its output from $`S_j`$ was the concatenation of $`k+1`$ copies of $`S_{j-1}`$. For example, $`E_2(U)=(1,3,2,2,2)`$, and $`E_2(1,3,2)=(1,3,1,3,1,3)`$. These checks exercise the input index and both copy counts separately.

Koteitan's Lean transcription gives stronger evidence about the intended natural-number computation. Its theorem `expand_eq_numeric` equates its transcription of the historical algorithm to the values of `OneY.Numeric.expand` at the **same** index, for every legal sequence. The theorem lives in Koteitan's port of the definitions. Its scope is the ideal natural-number algorithm. [Transcription and provenance](https://github.com/koteitan/googology-lean/blob/6da2de5cb3dae4a02004b0e06d1ae41131a067d9/Googology/Notation/Y/Yukito.lean#L1-L21) · [Formal equality](https://github.com/koteitan/googology-lean/blob/6da2de5cb3dae4a02004b0e06d1ae41131a067d9/Googology/Notation/Y/WellFounded.lean#L50-L62)

## Earlier analyses of this exact seed

Gomen1985's Chinese C-sequence analysis, in its original revision timestamped 23 April 2022 at 10:06:58 UTC, has the row `p2(p1(p1)) | C(2,3,4) | Y(1,3,2,3)`. The seed therefore has documented prior use even before the SuzukaFox correspondence. The row gives no schedule or move-count inequality. [Gomen1985, revision 5089](https://googology.fandom.com/zh/wiki/用户博客:Gomen1985/C数列分析?oldid=5089)

The Chinese catalogue credited to SuzukaFox (梅天狸) lists these four correspondences in its section on finite α. I checked the mathematical text in the original wikitext of revision 2473, dated 26 August 2025. The catalogue cites an earlier Zhihu series, whose original publication text I could not independently inspect. [Fixed revision of the catalogue](https://wiki.googology.top/index.php?title=Y_%E5%BA%8F%E5%88%97_vs_TBMS&oldid=2473) · [Cited original, part I](https://zhuanlan.zhihu.com/p/661481233)

| Transfinite Bashicu matrix | 1-Y word |
| --- | --- |
| $`(0)(1^\omega)`$ | $`(1,3)`$ |
| $`(0)(1^\omega)(1^\omega)`$ | $`(1,3,1,3)`$ |
| $`(0)(1^\omega)(1)`$ | $`(1,3,2)`$ |
| $`(0)(1^\omega)(1)(2)`$ | $`(1,3,2,3)`$ |

The right benchmark fixes $`F_0(x)=x+1`$, $`x+1`$ iterations at successors, entry $`x`$ at limits, the $`x+1`$-row short-BM4 seed at $`\Lambda[x]`$, and $`(\Lambda+\omega)[x]=\Lambda+(x+1)`$. For the left side Yukito fixes the increasing input and Naruyoko supplies the expansion index. The catalogue supplies neither a finite-step simulation between these two sides nor an inequality at each $`n\geq2`$. Such calibration matters even for $`\omega`$. With this successor convention $`F_\omega(1)`$ is 3 using $`\omega[n]=n`$ and 7 using $`\omega[n]=n+1`$. The two limit conventions name the same ordinal. Hunter's paper supplies wider background on well-ordering the Bashicu matrix system. The research question here additionally requires a quantitative argument for the specified finite 1-Y word. [Exact short-BM4 index conventions](https://github.com/hzyhhzy/laver-table-results/blob/99963e702ed4b898f28d936dbc9dcb78439af918/q5/README.md#which-fgh-value) · [Rachel Hunter, A proof of the well-ordering of the Bashicu Matrix System](https://arxiv.org/abs/2307.04606v3)

Original exposition © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Source credits](../SOURCES.md)
