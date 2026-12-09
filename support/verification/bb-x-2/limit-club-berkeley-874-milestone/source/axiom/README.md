# Which limit club Berkeley axiom the 874-state machine uses

maxilism

The additional axiom is equivalent over classical ZF (without Choice) to the existence of a limit club Berkeley cardinal, defined by Bagaria, Koellner and Woodin (Definitions 3.8 and 3.9) as a regular club Berkeley cardinal that is a limit of Berkeley cardinals. The encoded sentence implements Elliot Glazer's one-parameter accumulation criterion over James Chang's coded elementarity predicate. [Literal named formula](schema.json) · [Full decoded formula](axiom.ast) · [BKW Definitions 3.8 and 3.9](https://par.nsf.gov/servlets/purl/10149501#page=18) · [Glazer's accumulation criterion](https://github.com/elliotglazer/busy-beaver/blob/1f79078e1e890d8072734e33f897ab394998711f/research-notes/numerical-records-20261206/berkeley516/proto516-proof.md#proof-over-zf)

## From the machine back to the sentence

Run `python3 -IB source/axiom/check.py` from the packet root. It independently rebuilds the closed numerical operand from the pinned worker by adjoining the decoded limit club Berkeley sentence after extensional congruence and Foundation at stage zero. Both the 15,248-bit reference operand (from the 1,371-state table) and the 7,759-bit optimized operand reduce by pure beta conversion (`eta=False`) to that reconstruction with `Y` and `count661` held opaque.

The checker extracts the quoted formula directly from the normal form and verifies all 1,552 nodes, height 91, zero free variables, and 2,932 canonical ASCII bytes with SHA-256 `6d5d827ac8242c8f8fcff981aae4428bbddfb1c792549d30f20e5568c5e427c4`. Finite-model checks verify `Elem(d, j)` on $`d=\{0,1\}`$ and refute the sentence on all non-vacuous witnesses in $`V_3`$ and on all ordinals $`0, 1, 2`$ in $`V_4`$.

## Equivalence over pure ZF

The decoded sentence asserts the existence of a von Neumann ordinal $`\delta`$ such that for every $`U\subseteq\delta`$ there is $`k`$ with either $`k<\delta`$ or both $`k=\delta`$ and $`U`$ having no greatest element, such that every transitive set $`d`$ with $`k\in d`$ admits a comparison map $`j`$ and an ordinal $`c<k`$ moved by $`j`$ while fixing every ordinal below $`c`$ and satisfying

```math
\forall i<c\,[(\exists v\in U\, i<v)\to(\exists v\in U\, i<v<c)].
```

1. **Forward direction.** Given a regular club Berkeley limit of Berkeley cardinals $`\delta`$, bounded $`U\subseteq\delta`$ uses a Berkeley cardinal $`k<\delta`$ above a bound for $`U`$. Unbounded $`U`$ uses $`k=\delta`$ together with the club of accumulation points of $`U`$, constructed without Choice using uncountable regularity of $`\delta`$.
2. **Reverse direction.** Testing singletons $`U=\{\eta\}`$ for $`\eta<\delta`$ forces $`k<\delta`$, forces $`k>\omega`$ by evaluating at a limit rank containing $`\omega`$, and forces $`\eta<c<k`$ in every transitive $`d\ni k`$. The least $`\eta`$-proto-Berkeley ordinal is therefore a Berkeley cardinal between $`\eta`$ and $`k`$, giving cofinally many Berkeley cardinals below $`\delta`$. Testing unbounded $`U`$ shows $`\delta`$ meets every club, and testing the range of a strictly increasing continuous cofinal map $`g:\operatorname{cf}(\delta)\to\delta`$ with $`g(0)>\operatorname{cf}(\delta)`$ inside a transitive set where $`g`$ is parameter-free definable proves regularity of $`\delta`$ without Choice.

Arithmetic $`\Sigma^0_1`$-soundness of ZF plus a limit club Berkeley cardinal ensures every matched two-counter program halts.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
