# Which Berkeley axiom the 840-state machine uses

maxilism

The additional axiom is equivalent over classical ZF to the existence of an ordinary Berkeley cardinal. The machine enumerates James Chang's compressed existential sentence about a set $`a`$ and elementary self-embeddings moving members of $`a`$. The conversion to Bagaria, Koellner and Woodin Definition 3.4 is proven over pure classical ZF without the Axiom of Choice. [Literal named formula](schema.json) · [Full decoded formula](axiom.ast) · [Chang's two derivability theorems](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Logic/BerkeleyTheory.lean#L24-L55)

## From the machine back to the sentence

Run `python3 -IB source/axiom/check.py` from the packet root. It independently rebuilds the closed numerical operand from the pinned 661 worker by adjoining one formula after the extensional-congruence and Foundation entries of the initial theorem fold. Both the 13,089-bit reference operand and the 7,138-bit optimized operand reduce by pure beta conversion (`eta=False`) to that exact reconstruction with the closed fixed point and Church count held opaque.

The checker extracts the quoted formula at its fixed stage-zero position in the normal form and decodes its four Scott constructors and Scott natural membership indices. The full tree has 1,328 nodes, height 80, zero free variables, and 2,520 canonical ASCII bytes with SHA-256 `4b83bfdc0e7cc29f6acef64d3cbe63ab1a31fbc6b2aa29a52c678ab93562f82b`. Finite-model checks verify `Elem(d, j)` on $`d=\{0,1\}`$ (true only for the identity map) and refute the sentence on all non-vacuous witnesses in $`V_3`$ and on all ordinals $`0, 1, 2`$ in $`V_4`$.

Writing $`\operatorname{At}(g,x,y)`$ for a code containing the Kuratowski pair of $`x,y`$, the recovered sentence is

```math
\exists a\ \forall d\,
 [(\operatorname{Trans}(d)\land a\in d)\to
   \exists j\,(\operatorname{Elem}(d,j)\land
              \exists x\in a\,\neg\operatorname{At}(j,x,x))].
```

The object theory uses no Axiom of Choice or dependent choice. Arithmetic $`\Sigma^0_1`$-soundness of ZF plus a Berkeley cardinal ensures every matched two-counter program halts.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
