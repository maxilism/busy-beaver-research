# From a Church chain to binary transitions

Let $N$ be the value of the selected iteration of the chosen diagonal. An open normal form $f^N(x)$ for distinct neutral $f,x$ forces exactly $N$ requests to the external identity. Once the writer reaches the specified tape, each request consumes at least four binary transitions and the terminal consumes three.

## Input contract

Let d be the single leaf of a Polish application tree. Its word is `0`. An application of trees A and B has word `1 A B`, juxtaposing the three strings. Let `E` commute with application and encode the three constants as follows.

| Constant | Tree | Complete word |
|---|---|---|
| H | d | `0` |
| K | d d | `100` |
| S | (d (d (K d))) d | `11010110000` |

Hand the complete word to local state 6, the D0 port, with the head on the first cell of its first two-bit symbol and blank tape elsewhere. Each `0` is binary `10` and each `1` is binary `11`. D0 can also receive a nonempty forest representing a term together with its argument stack. Its ordinary start scan strips the leading application signs on the first tree, which places that tree's pending right children before the previous argument stack. In particular, omitting leading application signs is sound when the head and its resulting argument stack are preserved. The tables enter on this stripped representation.

## Simulation theorem

Suppose deterministic SK head reduction on t terminates at H with an empty argument stack. If this reduction makes k K-contractions and s S-contractions, then direct physical evaluation of E(t) reaches a clean D0 boundary on `0` after exactly k+3s completed dispatcher passes and halts with blank tape three binary transitions later. Each completed pass executes at least one binary transition, so this continuation of the blank boot takes at least k+3s+3 binary transitions.

The two primitive word identities used in the proof are reproduced here. A, B and C stand for complete Polish trees, and R is an empty suffix or a forest of complete trees. Every nonempty R ends in `0`. A pass begins and ends at D0 with clean exterior. Leading application signs can be discarded at the start of the pass. The window calculation below derives the identities from literal two-bit windows by marking the end of a finite tree, shifting the marked tree, copying a finite prefix, and removing the separators. Only the cases with zero or one application at the selector head are needed. · [Independent derivation](OBSERVER.md)

| Stripped word | One completed D0 pass |
|---|---|
| `0 0 A B R` | `A R` |
| `0 1 0 A B C R` | `A C 1 B C R` |

For K x y with already pending arguments R, exposure of the K head leaves `0 0 E(x) E(y) R`. The first row returns `E(x) R`, exactly the SK K-contraction. Neither y nor any discarded subtree is evaluated.

For S x y z with pending R, put X=E(x), Y=E(y), Z=E(z) and let KD be the complete tree K d. Its first boundary exposes d with unary selector d(K d), followed by d, X, Y, Z, R. The next three clean words, each before stripping, are

```text
KD X (d X) Y Z R
d (d X) Y Z R
X Z (Y Z) R
```

Here each parenthesized expression and KD denotes one complete tree. The selectors are unary, zero, unary in that order. The last line represents `x z (y z)` with R still pending. This calculation is uniform in X, Y and Z. None of them is inspected as an active selector. All trailing arguments stay complete, including when one of these trees is duplicated. The proof allows arbitrary finite trees as already supplied arguments to either contraction.

A head-reducing SK spine that reaches exactly H cannot previously stop at a partial S or K, or at H with unapplied work left on its stack. Such a configuration already stops SK head reduction before the required result. Therefore every nonterminal semantic step has a saturated K or S. Induction using the preceding calculations gives the stated dispatcher count, with legal complete-forest suffixes at every intermediate boundary. At the last boundary the word is a single physical leaf. The literal binary computation on its `10` is

| Local state | Head | Read | Write | Direction | Next |
|---:|---:|---:|---:|---|---|
| 6 | 0 | 1 | 0 | R | 6 |
| 6 | 1 | 0 | 0 | R | 34 |
| 34 | 2 | 0 | 0 | L | Z (halt) |

This proves the clean halt and completes the simulation. The word `00` consists of two physical leaves and has a different terminal behavior. The theorem specifically requires H with an empty stack.


## Single-pass window calculation


Write a Polish tree as `0` or `1XY` with complete trees X and Y. A nonleaf tree ends in 00. Starting at D0 with blank exteriors and any leading 1s suppressed, the next clean D0 entry reads the first symbol of the following **unstripped** word.

| Stripped input | Next word |
|---|---|
| `00 A B R` | `A R` |
| `0 1^p 0 A B C R`, positive p | `A C 1^p B C R` |

A, B and C are complete trees. The residual R is empty or a forest of complete trees. A nonempty such suffix ends in 0, as required by the physical cleanup. Here is a derivation from the actual symbol windows. Star a tree by changing its terminal 0 to #. [Raw rules, merged port map and packed table](receiver.json)

1. **E marks a tree.** Starting at its first symbol, E leaves its starred tree in place, with F on the cell immediately preceding it. For a leaf this is the single `E,0` rule. For `1XY`, E marks the 1, processes X by induction, and F encounters the marked root. F restores the root to 1 and B scans X until its terminal marker, restores it to 0, and enters E on Y. After Y, F scans left through restored data to the predecessor of the original root. Each scan is finite.
2. **Place A.** `D0` and `D1` initially leave `. 0^p . A B ...` with E on A. After marking A, the separating dot sends F to DISP. If p is positive, DISP on 0 retreats to the merged CZ_C0 port. It passes all earlier zeros and on the blank runs DISP0's `.,R,KY_FIND` arm. When p is zero DISP on its blank enters KY_FIND directly. KY_FIND runs right to the A marker and erases it. SHL_H and SHL0/1 carry the starred tree left by one position into the most recent gap. At the last bit SHL_H reads 0 for a nonleaf tree or the separating dot for a leaf. During any left carry scan the carried bit replaces the present bit and the displaced bit becomes the next carry. This explains the whole shift by induction on the crossed word length. SHL_CHK on a leading zero turns it into the next gap and repeats, taking p additional shifts. SHL_CHK on blank switches to SHL_RET, which crosses to the mark. SHL_AFTER, E and WRITE1 now turn all but the last of the p+1 vacated cells into 1s by moving the gap right. This leaves `A* 1^p . B ...` with E on B.
3. **Zero selector.** After marking B, DISP on the final marker of A restores it to 0. KZ_WIPE turns the gap and all of B into markers, leaving `A #^(1+len(B)) R`. GO_R_END, identified with B, scans to the right end. At a right blank it uses SHL_DOT, identified with CZ_W0. If the suffix ends in 0 it shifts that suffix one cell left through the marker and erases the old right edge. If the suffix is empty it erases the marker directly. REW returns to the next marker. Iterating deletes the full marker block, then REW returns across A to the first blank, entering D0 on `A R`.
4. **Positive selector.** After marking B, DISP on the final 1 of the selector sends KY_FIND to the B marker. One carry shift places starred B into its gap. SHL_CHK on that 1 switches to B, restores the terminal 0 of B, and E on the gap after B is followed by WRITE1 on B's terminal 0, leaving B intact. E now marks C in the configuration `A* 1^p B . C R`. DISP on B's final 0 retreats through the bit block to A's #. The left carry inserts 0, restoring A, and leaves a separator # after it. SHL_RET reaches that # with SHL_AFTER on the first 1 of the selector.
5. **Copy C.** At this moment the word has form `(A u) # (1^p B u) . V* R`, with u the copied prefix of C and V the unprocessed suffix. The star here marks the final bit. Initially u is empty. SHL_AFTER on 1 enters CZ_FIND, which crosses the middle block and passes the gap to CZ_RD. Reading an unmarked bit c moves the gap one cell right, puts c in the former gap, and sends CZ_Cc over the middle block. At the separator it starts a left carry which inserts c at the end of the left copy. The same configuration recurs with u one bit longer. When CZ_RD sees the final marker, it copies 0 while retaining that marker. The new word is `A C # 1^p B C # R`. CZ_FIND reaches the rightmost marker and enters GO_R_END. The cleanup in step 3 removes both separators and REW returns to D0 on `A C 1^p B C R`. The merge of DISP0 with CZ_C0 in step 2 is active even when p exceeds one. The projected raw CZ_C0 rule on blank was absent from the pre-merge rule list.


## Demand lemma

Use head reduction of a saturated S or K on the left spine, carrying any extra arguments. S a b c contracts to (a c)(b c), and K a b contracts to a. Each step expands to three or two successive leftmost β-contractions, respectively, at the head of the lambda interpretation. When the expansion has a β-normal form, this portion of its leftmost reduction is finite by standardization. An underapplied S or K as head would produce a leading lambda that persists in its β-normal form. A free variable as head preserves the number and order of its spine arguments during all later reductions. [Standardization, Theorem 3.2.3](https://www.cs.ox.ac.uk/andrew.ker/docs/lambdacalculus-lecture-notes-ht2009.pdf#page=47)

Apply this observation to any open SK term T on f,x whose lambda expansion has β-normal form fᵏ(x).

- If k=0, its finite head reduction ends in x with an empty argument stack.
- If k>0, it ends in f V with exactly one argument. The expansion of V has β-normal form f iterated k−1 times on x.

Replace f with a distinguished unary primitive tick whose head action returns its argument, and x with a distinguished terminal H. All contractions before the exposed variable head replay after this simultaneous substitution. Each selects an existing saturated S or K, so its operands can be erased, moved or duplicated in exactly the same positions. For k>0 the next term has head tick and operand V[tick/f,H/x]. One tick returns that operand. Induction on k gives a terminating head computation with exactly k tick requests ending in H with an empty stack. Identity functions used internally by C have no distinguished label. This counts disjoint requests even when the syntactic occurrences of tick arose by copying during evaluation.

## Realizing each request

Write d=Δ, Kₚ=d d, and Q(F,G)=d(d F)G for literal tape trees. The verified clean-boundary word rules give Kₚ a b → a and Q(F,G) a → F a (G a) in one dispatcher pass, preserving the spine remainder. Encode S by Sₚ=Q(Kₚ d,d). Its action Sₚ a b c → (Kₚ d) a (d a) b c → d(d a)b c → a c(b c) takes three passes. All intermediate selectors in this expansion have the required literal form. [Physical word rules and scope](OBSERVER.md)

Two external ticks illustrate the cost. Q(Kₚ,Kₚ) takes two passes, first producing Kₚ v (Kₚ v), then v. The ordinary SK identity Sₚ Kₚ Kₚ takes four passes per request. The final marker is the literal leaf d. A single leaf has c3 code `10`. D0 starting with this clean word erases it and halts in three binary moves.

These contracts apply when the handoff is a complete Polish application tree or its valid left-spine representation, and every argument suffix is a forest of complete trees. D0 erases any leading application symbols. The intended program is (C tick) H, with the two observers attached after source compilation. The demand lemma supplies the required operands for every saturated S, K or external tick and reaches bare H with an empty stack.

## The raw CoC source yields the required open normal form

Write Rep(U,n) for the assertion that U p q reduces by β alone to pⁿ(q) for two fresh variables p,q. Closure of β-reduction under simultaneous capture-avoiding substitution gives U A B →* Aⁿ(B) for arbitrary arguments A,B. This formulation covers the intermediate Church clocks of the diagonal iteration. It does not require a particular syntactic normal form of U by itself.

Use the [CoC source with named binders](coc-source.json). Represent a finite sequence E of pairs (t,T) by its right fold Fold(E,c,w), with empty fold w and cons fold c t T Fold(tail,c,w). Let R₀=λ_.F with F=λa b.b, and Rₙ₊₁=step Rₙ. For each valid finite context Γ, let G be its Church fold. The stronger stage invariant is Rₙ G c w →* Fold(derive(n,Γ),c,w) for fresh arbitrary c,w, with the emitted syntax considered up to reduction to its Scott representation. It is essential that the invariant quantifies over the callback, since the recursive calls pass callbacks other than the final size function.

- R₀ G c w → F c w → w. At the top, G=F represents the empty context. The successor stage returns c Star Box (G c (Rₙ G t1_fn w)). This places the axiom and Γ in front of the sequence generated by t1_fn.
- On a sort-typed first term, ext_G prepends (Var 0,shift(t1)) to the shifted entries of Γ, exactly in fold order. Rₙ on that context invokes t2_cb. For T2=Box its action on w is pi w. For T2=Star it is pi (lm w). For a variable or node T2 it is lm w. Here pi and lm are the partially applied callback c on the displayed product and abstraction judgments. This classification follows by eliminating Scott leaf indices 0, 1 and ≥2, and then the separate node case.
- On a product-typed first term, do_app invokes Rₙ on the original G. Its callback compares the domain A with each Tu. A match contributes c applied to the hereditarily normalized application and substituted codomain. A mismatch contributes I, and I w → w. All other first-term types likewise return I. Thus each invocation composes exactly the callbacks of the finite recursive stage, including repeated judgments. [Raw branches and accumulator](coc-source.json) [Explicit stage recurrence](coc_kernel.py)

In this induction all syntax and type tests precede callback use and are independent of c and w. Scott equality recurses on finite syntax. Hereditary substitution on the emitted well-typed judgments implements capture-avoiding simultaneous substitution and β-normalization. Its variable and binder cases retrieve or lift the substitution. Its application case traverses function and operand and performs one object-language β-contraction when the normalized function is a lambda. CoC strong normalization gives termination of these contractions, with structural traversal of finite syntax and index renaming between them. This uses ordinary strong normalization for well-typed CoC syntax. The untyped outer program contains Y and only needs the finite unfoldings for these calls. [Raw equality and hereditary substitution](coc-source.json)

The final callback c=λt T.sz(t) ignores T. With rigid f, the leaf branch gives sz(leaf) w →* f w. A node gives sz(node(a,b)) w →* sz(a)(sz(b) w), which prepends L(a)+L(b) occurrences of f, where L counts leaves. Structural induction works for every w, including an unevaluated suffix of the fold. Consequently an entire stage prepends exactly δ(n)=Σ L(t) occurrences of f, with one summand for each emitted pair. For rigid x the resulting f-chain ending at x is already β-normal. [Size and final callback](coc-source.json)

Given Rep(U,n), substitute step and R₀ for p,q to obtain U step R₀ →* Rₙ. The raw body therefore gives Rep(Δ U,δ(n)). Church 2 has Rep(2,2) directly. Induction over either finite iteration count gives the corresponding open Church numeral. The compact worker has a β-only conversion certificate against the named source. [Exact driver and raw input](syntax.py) [Archive β certificate](syntax.py)
