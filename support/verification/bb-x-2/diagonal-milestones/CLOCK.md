# The finite iteration clock

maxilism

For $u(a)=a^a$, define $g(n)=u^n(n)$, $B=g^4(2)$ and $X=2\uparrow\uparrow\uparrow5$. Here powers of functions denote iteration.

## The clock in the supplied terms

Write $C_n=\lambda f x.f^n(x)$, $`M=\lambda a.a\,a`$, $`F=\lambda n.(n\,M)\,n`$. For positive integers $a,b$, ordinary β-reduction of $C_a C_b$ gives $C_{b^a}$. Indeed iterating $C_b$ on a function $h$ $a$ times produces its $b^a$-fold iterate after application to an argument. With $a,b\ge1$ the corresponding two lambdas are present in the β-normal form. Hence $`M C_n =_\beta C_{n^n}`$ and $`F C_n =_\beta C_{g(n)}`$ for every $n\ge2$. The controller $C_2 C_2$ is $C_4$, so $`(C_2 C_2)F C_2 =_\beta C_B`$. The final two applications are to the selected diagonal and $C_2$, in that order.

Put $T(0)=1, T(k+1)=2^{T(k)}$. On integers $a\ge2$, $a^a\ge 2^a$. Consequently $g(n)\ge T(n+1)$ and $g^3(2)\ge T^3(2)$, where powers of $T$ also denote function iteration. This gives $B\ge T(g^3(2)+1)\ge 2^{T^4(2)}$. Under the usual Knuth recursion $T^4(2)=X$. All the inductions here concern finite natural numbers.

The checker opens the closed BLC into its clock, worker and seed. It compares the worker structurally to the pinned 1,472-bit CoC function or the pinned 897-bit Z₂ function, using the native variable encoding of each archive. The final seed is literally $C_2$. It normalizes the BLC with $F$ held inert and separately normalizes the certified SK driver with $D,F$ held inert. Both give $`(F^4(C_2))\,D\,C_2`$. The compiler fragments for $M,C_2,F,D$ pass β-only comparison after interpreting S and K as lambdas. The self-application leaf stays inert inside the worker during comparison, and substituting its closed source reconstructs the exact pinned term. The verifier uses call-by-need normalization and directly expands S and K into binary trees of the physical Δ primitive. [Source verifier](syntax.py) · [Programs and SK certificates](certificates.json)

## The diagonal under two fresh arguments

Let $\operatorname{Rep}(U,n)$ mean that $U f x$ has β-normal form $f^n(x)$ for fresh $f,x$. For either archived worker $D_j$, the source proof gives $\operatorname{Rep}(D_j U,d_j(n))$ whenever $\operatorname{Rep}(U,n)$. The CoC function $d_j=\delta$ sums leaf counts with derivation multiplicities. The Z₂ function $d_j=D$ sums the values of the ground entries in its finite typed stage. The Z₂ argument admits arbitrary represented Church clocks, uses Scott numerals internally, and accounts for the compact term's final η contraction by saturation. The bar-recursive totality and operational adequacy proof applies in classical ZFC. Since $C_B D_j C_2 =_\beta D_j^B(C_2)$, ordinary induction on the finite $B$ yields the desired open normal form with $N'_j=d_j^B(2)$ occurrences. This only requires the β-normal form at those two fresh arguments. [Observer proof](OBSERVER.md) · [Scott adequacy](SCOTT.md)

## Strict numerical comparisons

The CoC stage multiset is nondecreasing at each fixed context. Induct simultaneously over all contexts. Preserve each axiom or context-entry occurrence by its branch. For formation and abstraction, inject the chosen domain premise and the chosen body premise in the identical extended context. For application, inject both premises and replay the same type comparison and hereditary substitution. The branch and the distinguishable premise occurrences recover the original derivation occurrence. Consequently the sum of leaf counts is nondecreasing. There is also a direct strict growth bound at every $m\ge2$. Put $A_1=\star$ and $A_{m+1}=\Pi x{:}\star.A_m$. In every valid context, $A_m{:}\Box$ occurs at stage $m$. This follows by choosing the sort axiom and the product branch with $A_m$ in the extended context. The closed subject has $m$ leaves. The distinct sort axiom at stage $m\ge2$ contributes one additional leaf. Thus $\delta(m)\ge m+1$. [Literal CoC recurrence](coc_kernel.py)

For Z₂ the clocked type lists nest because each next list consists of the ground type and all arrows over the preceding list. Ordered type pairs inject by injecting each endpoint. Hence the multisets of initial numeric and combinator instances nest as the clock increases. The carry-plus-application stage operator preserves multiset inclusion and contains its entire input. Its typed ground entries have nonnegative values, so $D(n)$ is nondecreasing. Keep only the initial zero, one continuing occurrence of the primitive successor, and their carry or successor-application contributions in each stage. The resulting paths of length $n$ include $\binom{n}{k}$ distinguishable occurrences of value $k$. Therefore $D(n)\ge\sum_k k\binom{n}{k}=n 2^{n-1}>n$ for $n\ge2$. [Named Z₂ worker](z2-source.json)

For either worker, let $a_i=d_j^i(2)$. The last two arguments give $a_i\ge i+2$. Since $a_{B-2}\ge B>X$ and $d_j$ is nondecreasing, $a_{B-1}\ge d_j(X)$. The last application strictly increases the result and proves **$`N'_j>d_j(X)`$**. Also $`N'_j-a_{16}\ge B-16`$. Four times this margin exceeds each sixteenfold writer cost in the table. Hence each boosted runtime lower bound strictly exceeds the corresponding sixteenfold numerical lower bound.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
