# Proof outline for the 397-bit term

maxilism

The term adapts maxilism's d1 rule. Free Return, the calculus and the method of extracting witnesses are [hzyhhzy's](https://github.com/hzyhhzy/busy-beaver-results/blob/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/theory.md).

Let $V$ be the round described below. Put $x_0=2$, $`x_{j+1}=V(x_j)`$ and $Y=x_{16}$. The theorem `BBZ.DOne.T397.result397` in [Result397](lean/Result397.lean) proves the following.

* The [397 literal bits](lean/Raw397.lean) encode a closed term of size 397 in binary lambda calculus. Decoding with fuel 397 gives that term with no bits left over.
* A term is reachable from it by β-reduction and has no redex if and only if it is the Church numeral of $Y$. Thus a full normal form exists and is unique. Its encoding has length $5Y+6$.
* `Loader.Returns m` holds exactly when `m = Loader.number`, and **`Loader.number` is strictly less than $Y$**.

Here `Loader.Returns m` means the [arithmetic model](lean/Loader.lean) returns $m$ with some finite fuel. See the [README](README.md) for the connection to C. The normal form theorem does not assert termination of every reduction strategy.

## 1. A round

Fix a radix $O\ge 2$. A call has a height, a table and an entry counter $n$. The round starts at height $O$ on the empty table with $n=O$. A row $(k,P,f)$ saves a height $k$, an earlier table $P$ and a map $f$ on numerical labels. Its **level** is $r=O-1-k$, its **label** is $i=O^k$ and its **tag** is $f(i)$.

At height zero the result is $n^O$. At height $h+1$ sweep the table $T$ in order with an accumulator $m$ starting at $n$. Each row has two possible outcomes.

* **Reject** when $f(i)\ge 2i$. Replace $m$ by $m^n$.
* **Return** when $f(i)=i$. Call height $k$ with counter $m$ on $P$ followed by a renamed copy of $T$. Replace $m$ by the result.

After the sweep, **grow** by appending $(h,T,\mathrm{id})$ to $T$. The answer is the result of calling height $h$ on this table with the final $m$. Along a path of growth steps the calls visit levels in increasing order and labels in decreasing order.

To copy a row, rename the outputs of its map. For an output $x$ used in the run, look in $P$ for a row of level below $r$ with tag $t$ such that $f(t)=x$. Use $t$ on a match. Otherwise keep $x$ if $x<i$ and use $nx$ if $x\ge i$. The multiplier is the entry counter throughout the sweep.

**First round.** At $O=2$ the empty sweep grows a single identity row of height 1 and label 2. It returns to height 1 on a copy of itself. Its saved table was empty, so the copy has tag $2\cdot2=4$. Exact doubling rejects. The accumulator becomes $2^2=4$, and growth to height zero gives $4^2=16$. This finishes the return. The sweep on the identity row now grows to height zero and gives $16^2=256$.

See [Reverse397](lean/Reverse397.lean) and [Two397](lean/Two397.lean).

## 2. Why the recursion terminates

A return can increase the height. [Ghost](lean/Ghost.lean) proves **accessibility**: no endless chain of calls can start at the empty table. It allows a return at any level whose label the map fixes. Each label read by the copy must be a higher level's unchanged label, a lower level's saved value recovered through $f$, or a fresh value from which the old one can be decoded.

Give each level a promise: extending a saved table by rows that pass their checks and obey these restrictions gives an accessible call. The promise takes lower levels' data as arguments and depends only on higher levels' fixed label assignments. So we can assign the promises from the highest level down, even for labels with no row yet.

When growth saves a row, induction at the smaller height supplies its check, including the promises for its saved call. On a return, $f(i)=i$ gives back the promise at the chosen level. The copy passes its checks by keeping the higher assignments, recovering the lower ones through $f$ and decoding the fresh labels. Thus the return is accessible even at a larger height.

**Startup.** The first row has label $O^{O-1}$, which can exceed the initial counter $O$. Its return moves that label to $O^O$. The copy rejects, bringing the counter to $O^O$ as well. From here on the multipliers are powers of $O$ with exponent divisible by $O$. Exponents modulo $O$ distinguish the levels, with one special rule: 1 belongs to level $O-1$ and positive exponents divisible by $O$ belong to level zero. Every tag is its row's label or at least $O^O$, which explains the two outcomes.

**Later sweeps.** The usual bound on labels in use is $x\le n$. Every tested label $i$ is at least 2, since growth adds the row of height zero only when the sweeps are over. Thus a fresh $nx$ with $x\ge i$ lies strictly above $n$. Division by $n$ recovers $x$. The saved maps remain injective on the labels they use.

A return on the first row may raise the bound to $n^2$ while the saved tables still satisfy the bound $n$. That row saved the empty table, so its copy comes first and rejects immediately, raising the counter to $n^n$. Later copies fit since $n\cdot n^2\le n^n$ for $n\ge O^O$. Induction on accessibility gives a run with $V(O)\ge O^O$. All runs from the same start agree.

See [Tint397](lean/Tint397.lean), [Move397](lean/Move397.lean), [Solve397](lean/Solve397.lean) and [Progress397](lean/Progress397.lean).

## 3. From calls to β-reduction

The driver builds a stack of functions starting with the height zero function and label 1. Each new layer saves the preceding function and the current label, then passes the label multiplied by $O$ to the next step. Thus the outermost layer has the largest label.

The term represents a label by a count of wrappers that cancel in pairs. For example, when searching for $x$, let a saved row have label $j$ and tag $t$, and put $y=f(t)$. The test in [Probe397](lean/Probe397.lean) is $y\le x$ and $j>i+x-y$. If $y<x$, the gap between powers gives $x\ge 2y$ and $y\ge j$, so the test fails. At equality it asks for $j>i$, exactly the lower levels.

`Pair397` checks both outcomes of a row. `Read397` follows the finite run to show that the driver takes the Church numeral of $O$ to that of $V(O)$.

A Church numeral applies a function to a starting value the indicated number of times. In `(λR. R R R driver R) 2`, the expression `(2 2) 2` represents 16. [Shell397](lean/Shell397.lean) iterates the driver that many times from 2 and obtains the full normal form. Uniqueness follows from confluence.

## 4. How one sweep can serve many cuts

The witness argument for Loader needs to choose the level at which a row returns. In $V$ each row tests only its own label. To connect the two, compare $V$ with a second round $S$ from [Schedule](lean/Schedule.lean).

$S(a)$ starts at height $a$ with counter $a$ and an empty table. A row of saved height $k$ has level $k$ and label $a^{a-1-k}$. At height $i+1$ every row tests the same label $I=a^{a-1-i}$, called the cut. The sweep starts at $n^n$. A row rejects for $f(I)>2I$, replacing $m$ by $m^n$. For $f(I)=I$ it returns at its saved height $k$, using the renaming of part 1 with level $i$, cut $I$ and multiplier $n$. Growth is unchanged and height zero returns $n$. We show

```math
2\le a,\quad 2a+2\le O \quad\Longrightarrow\quad 2S(a)+2\le V(O).
```

In $V$ the first $a$ identity rows serve as **anchors**. Each row of $S$ gets a block of siblings in $V$, one at each level $a+i$ for $0\le i<a$. For a sweep at cut $i$, select that sibling in every block, preserving order. A dictionary maps each cut label to its counterpart. The row maps respect this dictionary, so a return in $S$ forces a return in $V$. The inverse search on lower levels restores the saved correspondence.

To make another block we need to revisit level $a$. Call the next level for growth the **cursor**. At height $H$ in $V$ it is $O-H$. At height $k+1$ of $S$ we keep anchors $0,\ldots,k$ at the front of the table of $V$. **Build the whole block before using anchor $k$**. Every sibling then saves all those anchors. This path in the call tree simulates one growth step for $a=3$ and $k=1$. It omits the intervening sweeps. The table $U$ starts with anchors 0 and 1. Primes mark the renamed copy.

```text
                          cursor    table in V
start                        3      U
grow through 3, 4, 5         6      U  3  4  5
return on anchor 1           2      0  U'  3'  4'  5'
grow through 2               3      0  U'  3'  4'  5'  2
```

The anchor restores its own prefix. Its level is below every sibling level, so the copy keeps all the pure cut labels in the dictionary. Other entries move with the copy. We are back at cursor 3 with one fewer required anchor. A return in $S$ to a saved height $k$ also needs a reset. The sibling at level $a+i$ resumes at cursor $a+i+1$, past the start of the block. Its saved table restores at least $k+1$ anchors, so anchor $k$ is available again.

For entry counters $n$ in $S$ and $N$ in $V$ maintain $N\ge 2n+2$. The first anchor lies outside the selected blocks. It yields at least $N^N\ge 2n^n+2$, covering the scheduled sweep's starting value. At accumulator $M\ge N$, either outcome in $V$ gives at least $M^N$ since a return yields at least $M^M$. Thus a scheduled rejection is covered either way. Skipped rows never decrease the accumulator. Induction on the scheduled run proves the inequality.

See [Rows397](lean/Rows397.lean), [Back397](lean/Back397.lean), [Align397](lean/Align397.lean) and [Covers397](lean/Covers397.lean).

## 5. A witness bound

The calculus has numbers, sets of numbers, sets of those sets and so on. In the restricted calculus (`Restricted`), a set definition may use free parameters of types no higher than its elements. Quantified variables can have higher types. The induction rule allows only numerical free parameters.

Suppose a restricted proof refutes the negation of $`\forall i\,\exists w\,R(i,w)`$ for a numerical relation $R$. Write $K$ for its width, $d$ for its height and $P$ for the depth of nested numerical bounds. Then

```math
i\ge (4P+14)d+2K+91 \quad\Longrightarrow\quad \exists w\le S(i)\quad R(i,w).
```

Interpret formulas at calls with a numerical budget. Growth increases the budget and saves a table. To recover a saved table, start at a positive height and require the initial identity row in both the current and saved tables. Choose a cut $r$ with $r+2\le a$ whose label the selected row's map fixes. Follow growth down to height $r+1$. If necessary, first return on the initial row to reach height $a-1$. That temporary copy preserves the chosen cut label. Returning on the selected row restores the initial row from its saved table.

Each such budget is bounded by the round's output. If no witness fits any budget, the input $i$ makes the negated statement hold in this interpretation, contradicting the refutation. [SReal](lean/SReal.lean) supplies the calls, `SSound` proves soundness and [SPath](lean/SPath.lean) extracts the bound.

## 6. Getting Loader's proofs into the restricted calculus

Loader's `derive` packs a list of typing judgments into an integer. To bound the sizes of the terms it writes, the proof bounds the lengths of reductions of the terms before normalization. Interpreting types by classes of terms with suitable reduction properties gives [numerical bounds](lean/Bound.lean) in the ordinary calculus. These proofs can use parameters of higher type than the elements of a set they define.

[The translation](lean/GTree.lean) collects only the formulas used to define sets in the given proof. It limits the set quantifiers to domains built for this finite list, leaving numbers alone. An **exact output** of a definition contains precisely the permitted inputs satisfying its translated formula. Two steps are needed.

**Admission.** Order the domains together, marking each set with its type. Seed each relevant set type with its empty set. A deterministic rule chooses a missing set among outputs exact for the current domains, using the order already built to choose parameters. Exactness can change as the domains grow. Two valid orders agree up to the end of the shorter one: at a first disagreement the same past forces the same next set. Their union is closed, since another permitted point would give a valid extension and hence already belong to the union. Every existing exact output for permitted parameters is therefore admitted.

**Existence.** Suppose $A(x,p)$ has no exact output for some permitted set parameter $p$. Take the least such $p$. The formula “there exists a least failing $p$ and $A(x,p)$ holds for it” binds $p$, removing one free parameter. Repeating this argument reduces to an allowed set definition. Since the least failure is unique, the set this gives is exactly the missing output, a contradiction.

See [BFinish](lean/BFinish.lean), [BFrame](lean/BFrame.lean), [HighCollect](lean/HighCollect.lean), [GClosure](lean/GClosure.lean) and [Guarded](lean/Guarded.lean).

## 7. Five calls

Write $f_0(t)=t+1$ and $`f_{j+1}(t)=f_j^t(t)`$, with the superscript counting iterations. For numerical goals as in part 5, the translation takes a proof with threshold at most $2^{4k+40}$ to a restricted one with threshold at most $f_{101}(k)$ for $k\ge100$. The witness bound also gives $f_j(i)\le S(i)$ when $j<2^m$ and $i\ge 2m+73$.

Set $b_1=99$ and $`b_{j+1}=S(b_j)`$. Taking $m=3$ and $j=6$ gives $`b_2\ge f_6(99)`$. Suppose $N\ge99$ bounds both the argument and the packed list at entry to `derive`, and $`b_j\ge f_6(N)`$.

1. It suffices to consider typing derivations with at most $c=5^{N+1}$ rules. [RecC](lean/RecC.lean) bounds the measures of the corresponding terms before normalization by $k=f_{2^{c+100}}(c+100)$. The next value $i=b_{j+1}$ reaches $f_{101}(k)$, enough to apply the witness bound.
2. For each term we obtain a bound $m$ on reduction lengths with $`f_7(\max(m,i))\le b_{j+2}`$. Take the largest $m$ allowed by this inequality. Reduced terms have size at most $k^{2^m}$. The [packing bound](lean/LPc.lean) and `twoSteps` in [SEndgame](lean/SEndgame.lean) then give a new bound $N'\ge99$ on the result with $`f_6(N')\le b_{j+2}`$.

The first call starts with argument 99 and accumulator 0. Each of the next four uses the previous result as both argument and accumulator. Five pairs of steps take us from $b_2$ to $b_{12}$. Since $N'<f_6(N')$, [SEndgame](lean/SEndgame.lean) obtains `Loader.number` below $`b_{12}\le b_{16}`$. Finally $`x_1=256\ge 2b_1+2`$. The comparison of rounds gives $`x_j\ge 2b_j+2`$ through $j=16$, as required in [End397](lean/End397.lean).

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
