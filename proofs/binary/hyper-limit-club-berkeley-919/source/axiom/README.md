# Which limit HLCB axiom the 919-state machine uses

maxilism

The additional axiom asserts in pure classical ZF (with zero Choice) the existence of a regular club Berkeley cardinal $`\delta`$ that is a limit of hyper-limit club Berkeley cardinals $`\kappa\in H_\kappa`$, where $`H_0`$ is the class of regular club Berkeley cardinals and $`H_\alpha=\{\gamma\in H_0 : \forall\beta<\alpha,\ H_\beta\cap\gamma\text{ is unbounded in }\gamma\}`$. [Literal named formula](schema.json) · [Full decoded formula](axiom.ast)

## From the machine back to the sentence

Run `python3 -IB source/axiom/check.py` from the packet root. It independently rebuilds the closed numerical operand from the pinned worker by adjoining the decoded limit HLCB sentence after extensional congruence and Foundation at stage zero. Both the 16,944-bit reference operand and the 8,349-bit optimized operand reduce by pure beta conversion (`eta=False`) to that exact reconstruction with `Y` and `count661` held opaque.

The checker extracts the quoted formula directly from the normal form and verifies all 5,073 nodes, height 125, zero free variables, and 9,541 canonical ASCII bytes with SHA-256 `7e4acdce1dcb8c21fe3d52e721da6c43608e19ab0c6d9993ed7334ee0c45213e`. Finite-model checks verify `Elem(d, j)` on $`d=\{0,1\}`$ and refute `CB(x)` on all four elements of $`V_3`$ (preventing vacuous successor-ordinal witnesses), as well as refuting `CB` and the full sentence on all ordinals $`0, 1, 2`$ in $`V_4`$.

## Choice-free semantics over pure ZF

The helper predicate `CB(k)` requires $`k`$ to be a nonzero limit ordinal (`Ordinal(k)`, `Some(x, Member(x, k))`, `Unb(k, k)`) such that for every unbounded $`U\subseteq k`$ and every transitive $`d\ni k`$, there is a comparison map $`j`$ on $`d`$ with critical point $`c<k`$ satisfying `Unb(U, c)`.

1. **Equivalence of `CB(k)` with regular club Berkeley.** Testing $`U=k`$ in a limit rank containing $`\omega`$ forces $`k>\omega`$, so every transitive $`d\ni k`$ contains $`\omega`$ as required by Chang's elementarity theorem. Assuming $`\mu=\operatorname{cf}(k)<k`$, a continuous strictly increasing cofinal map $`g:\mu\to k`$ with $`g(0)>\mu`$ is parameter-free definable in $`D=A\cup\{A,\{A,g\}\}`$ for a limit rank $`A\ni g,k`$, contradicting movement of $`c=g(\beta)`$ for $`\beta<\mu<c`$. Thus $`k`$ is regular without Choice, and `Unb(C, c)` forces $`c\in C`$ for every club $`C\subseteq k`$. Conversely, if $`k`$ is regular club Berkeley then the accumulation points of any unbounded $`U\subseteq k`$ form a club constructed without Choice.
2. **Equivalence of `HLCB(k)` with $`k\in H_k`$.** The formula `HLCB(k)` asserts `CB(k)` together with a set $`F`$ satisfying: for every $`\alpha<k`$ there is $`X`$ with $`(\alpha,X)\in F`$ and `Unb(X, k)`, and for every $`\alpha<k`$ and every $`X`$ with $`(\alpha,X)\in F`$ (universal guard over $`X`$ preventing multi-valued leaks), every $`\gamma\in X`$ satisfies $`\gamma<k`$, `CB(gamma)`, and for every $`\beta<\alpha`$ there exists $`Y`$ with $`(\beta,Y)\in F`$ and `Unb(Y, gamma)`. By transfinite induction on $`\alpha<k`$ in pure ZF, every $`X`$ with $`(\alpha,X)\in F`$ is contained in $`H_\alpha\cap k`$, so `Unb(X, k)` forces $`H_\alpha\cap k`$ unbounded in $`k`$ for all $`\alpha<k`$, giving $`k\in H_k`$. Conversely, if $`k\in H_k`$, Separation defines $`G(0)=\{\gamma\in k : \operatorname{CB}(\gamma)\}`$ and transfinite recursion on $`k`$ defines $`G(\alpha)=\{\gamma\in G(0) : \forall\beta<\alpha,\ G(\beta)\cap\gamma\text{ unbounded in }\gamma\}`$ as a unique function $`G:k\to\mathcal{P}(k)`$ in pure ZF without Choice, and $`F=\{(\alpha,G(\alpha)):\alpha\in k\}`$ witnesses `HLCB(k)`.
3. **Outer limit statement.** The sentence `limit_hlcb` asserts $`\exists\delta\,(\operatorname{CB}(\delta)\land\forall\eta<\delta\,\exists\kappa<\delta\,(\eta<\kappa\land\operatorname{HLCB}(\kappa)))`$.

Identification of this particular hierarchy with the external convention used for the wiki 1,435-state benchmark entry and a finite-input comparison against its fast-growing representative remain separate benchmark obligations. Arithmetic $`\Sigma^0_1`$-soundness of ZF plus this choice-free limit HLCB sentence ensures every matched two-counter program halts.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
