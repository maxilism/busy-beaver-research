# Proof guide for the ordered Laver stacks

maxilism

[Results.lean](lean/Results.lean) connects three parts of the proof. The transition tables implement stack operations. Each trial evaluates a product in a finite Laver table. The first successful trial gives a lower bound on the number of transitions. See the [machine tables and statements](README.md) for the results in the `LaverStacks` namespace.

## The product of a stack

At order $m$ the width is $N=2^m$. Write $a \star b$ for the entry in row $a$, column $b$, with both inputs in $1,\ldots,N$. The [recurrence](lean/LaverFamily.lean) is

$$
N \star b=b,\qquad a \star 1=a+1,\qquad a \star (b+1)=(a \star b) \star (a+1).
$$

The last two rules use $a < N$, and the last uses $b < N$. For $a < N$ the entry satisfies $a < a \star b \le N$. Thus the recursion can use an earlier column of the same row and any column of a higher row. Lean uses the lexicographic measure $(N-a,b)$.

At each trial the stack is nonincreasing from left to right, with entries between 4 and $N$. The top is at the left. The [stack rules](lean/StackBase.lean) implement [hzyhhzy's ordered stack algorithm](README.md#sources).

| Stack | Action |
|---|---|
| $N$ followed by any tail | Pop $N$. |
| A single $a < N$ | Halt. |
| $a,b$ followed by a tail, $a < N$ | Replace the pair by $b$ copies of $a+1$, preserving the tail. |
| Empty | Double $N$ and restore the initial stack. |

`Spec.pair` in [StackEval.lean](lean/StackEval.lean) proves that a top pair $a,b$ reduces to $a \star b$ without changing the tail. The pop rule handles $a=N$. Otherwise, the first copy of $a+1$ gives $a \star 1$. After $j$ copies give $a \star j$, the next gives $(a \star j) \star (a+1)=a \star (j+1)$. The new left factor exceeds $a$, so induction on $N-a$ justifies the pair reductions. Even when a product equals $N$, the lemma stops with that value still on the stack.

Folding the whole stack leaves its product as a singleton. At order 3, the accumulators after each entry are

| Stack | Accumulators |
|---|---|
| `[6,6,6,6,5,4]` | `6,8,6,8,5,8` |
| `[5,5,5,5,5,4]` | `5,6,7,8,5,8` |

Both trials end at $N=8$, so the machines pop the last entry and retry at width 16. `Hit` means the product differs from $N$. `Wins` requires a hit at order $m\ge 3$ and no hit from order 3 through $m-1$.

## From blank tape to a trial

Both machines encode successive differences as lengths of runs of `1`, separating them by `2`. Write $W_d(N,S)$ for the tape word at stack $S$, with juxtaposition denoting concatenation and powers denoting repetition.

```math
W_d(N,[])=1^{N-d},\qquad W_d(N,a::S)=1^{N-a}\,2\,W_d(a,S).
```

At a stack boundary the head scans the first symbol of the word. The 7×4 machine keeps a `3` immediately to its left. All other exterior cells are blank.

| Machine | $d$ | State | Immediately to the left | Word at the first trial |
|---|---:|---|---|---|
| [7×4](lean/Seven.lean) | 3 | `A` | `3` | `11222212121` |
| [10×3](lean/TenSpec.lean) | 2 | `E` | `0` | `111222221211` |

For example, an initial `2` encodes a top entry equal to $N$. Popping it leaves exactly the word for the tail. For a pair $a,b$ with $a < N$, the input starts with $`1^{N-a}\,2\,1^{a-b}\,2`$. After expansion it starts with $`1^{N-a-1}\,2^b\,1^{a+1-b}`$. Both prefixes precede the same word $W_d(b,S)$ for the tail $S$. The proofs in [SevenArith](lean/SevenArith.lean) and [TenExpand](lean/TenExpand.lean) follow the tape sweeps for arbitrary run lengths.

[SevenBoot](lean/SevenBoot.lean) proves initialization and doubling for 7×4. [TenInitial](lean/TenInitial.lean) proves that 10×3 reaches the first trial from blank in 141 transitions. [TenDouble](lean/TenDouble.lean) and [TenRetry](lean/TenRetry.lean) prove its retry rule. In each case initialization takes at least three transitions. Each pop, expansion and retry takes at least one transition. The nonzero singleton leads to a halt.

These properties give a [witness](lean/Witness.lean). If there is a hit, all earlier misses lead to the first hit and hence to a halt. If every trial misses, `Spec.misses` supplies runs of arbitrarily large length. A run cannot continue through a halt, so a finite halting time is impossible. This proves the equivalence of halting and the existence of a winning order without any assumption on row periods.

## Row periods and valuations

At order $m$, write $\nu(x)$ for the largest integer $j$ such that $2^j$ divides a positive representative $x$. Thus $\nu(x)=m$ exactly at $x=N$. For row $x$ and $0\le i\le m$ put

$$
J(x,i)=\nu(x\star 2^i).
$$

The notation leaves the order $m$ implicit. In [LaverBasic](lean/LaverBasic.lean) the corresponding term is `F ordinary m x i`. These properties follow from the finite recurrence.

- [Projection](lean/LaverProj.lean) proves that the last column is zero and that halving the width projects products to products. [Iteration](lean/LaverReduce.lean) gives reduction modulo $2^j$ for $j\le m$, with residue zero represented by $2^j$. Projection replaces each valuation by its minimum with $j$.
- If an entry equals $N$, the next column, when present, restarts the row. By [the row period lemma](lean/LaverLocal.lean), the zero columns are exactly the multiples of the first zero column. This column divides $N$, so it is a power of 2. Applying this fact at each projected order gives $\nu(x\star y)=J(x,\nu(y))$.
- [LaverAction](lean/LaverAction.lean) proves $J(x,i)\ge i$ and $J(x,i)=i$ for $i < \nu(x)$. For a fixed row, the values increase strictly until they reach $m$, then stay at $m$. Left distributivity gives

$$
J(x\star y,J(x,i))=J(x,J(y,i)).
$$

Suppose $J(x,i)=j < m$. At order $j+1$, projection gives $J(x,i)=j$ and strict increase gives $J(x,i+1)=j+1$. The first zero column is therefore $2^{i+1}$. At every order from $i+1$ to $j$, column $2^i$ was already zero. Thus $Q(x,i+1)=j+1$ in the [notation of the halting criteria](README.md#halting-criteria). Conversely, once this threshold exists, column $2^i$ stays nonzero and its valuation is always $Q(x,i+1)-1$. See `row_first` and `row_lift` in [LaverPeriod](lean/LaverPeriod.lean).

## The two trial products

Four copies of $x+1$ fold to $x\star 4$. Thus both products have the form $((x\star 4)\star 5)\star 4$, with $x=5$ for 7×4 and $x=4$ for 10×3. Write $V(x)$ for the valuation of this product. At order 5 the [small table certificate](lean/LaverSmall.lean) gives

$$
(1\star 4,2\star 4,3\star 4,4\star 4,4\star 8,5\star 4)=(16,16,16,8,16,32).
$$

At every order $m\ge 5$, projection gives $J(1,2)=J(2,2)=J(3,2)=4$, $J(4,2)=3$, $J(4,3)=4$ and $J(5,2)\ge 5$. Since $\nu(x\star 4)>2$ for both rows, $J(x\star 4,2)=2$. Set $s=J(5,2)$ and $r=J(1,4)$. Left distributivity gives $V(x)=J(x\star 4,s)$.

With $y=1$ and $i=2$ the same identity gives $J(x+1,J(x,2))=J(x,4)$. Successively taking $x=1,2,3,4$ yields

$$
J(2,4)=J(3,4)=J(4,4)=J(5,3)=r.
$$

Repeating the first three steps with $i=4$ gives $J(4,r)=J(1,r)$. These are [`common` and `common_next`](lean/LaverCompare.lean).

**7×4.** Applying left distributivity to $5\star 4$ gives $V(5)=J(5,J(4,2))=J(5,3)=r$. At order 5, $5\le s\le r\le 5$, so the trial misses. Orders 3 and 4 miss by projection. The first success is therefore at $a=Q(1,5)$, if it exists. This is [`seven_period`](lean/LaverEnd.lean).

**10×3.** The recurrence gives $(4\star 4)\star 5=4\star 5$. Thus $V(4)=J(4\star 5,2)$ for all $m\ge 3$. We next bound the first successful order using fixed rows of the table.

### Necessary row periods

Suppose the 10×3 product is nonzero at order $n\ge 3$. Work at order $m=n+5$. By projection its valuation $V=V(4)$ at this larger order is still below $n$. In addition to $r,s$ write

$$
p=J(6,2),\qquad w=J(7,2),\qquad Z=5\star 5,\qquad Y=Z\star 5,\qquad X=Y\star 5=4\star 4.
$$

Then $s\le J(X,s)=V < n$. From $x\star 2=(x+1)\star(x+1)$ and the first column we get $J(1,1)=2$, $J(5,1)=J(6,1)=3$ and $J(7,0)=3$. Left distributivity with $y=1,i=1$ now gives $J(6,3)=s$ and $J(7,3)=p$. Strict increase gives $5\le w < p < s$.

At order $s$, row 5 vanishes at column 4, so column 5 restarts at 6. Thus $Z\equiv 6\bmod 2^s$. Projecting $Y$ to order $p$ gives $6\star 5=7$ there by the same argument. Since $p < s$ and $w < p$, we have $J(Z,2)=p$ and $J(Y,2)=w$ at order $m$. Left distributivity now gives

$$
J(X,w)=J(Y,s),\qquad J(Y,p)=J(Z,s),\qquad J(Z,s)=J(5,s).
$$

Because $J(X,s)=V < m$, increasing the input from $w$ to $s$ increases the value by at least $s-w$. In particular $J(Y,s)<m$, so increasing the input of row $Y$ from $p$ to $s$ gains at least $s-p$. This proves [`ten_gap`](lean/LaverEnd.lean),

$$
J(5,s)+(s-p)+(s-w)\le V < n.
$$

Consequently $q=Q(5,3)=s+1\ge 8$ and $v=Q(5,q)=J(5,s)+1$ exist. The two gaps sum to at least 3, giving $v+3\le n$. Also $s < J(5,3)=r$ and $r+(s-3)\le J(5,s)$. Thus $a=Q(1,5)=r+1$ exists with $q < a$ and $a+(q-4)\le v$. This argument applies to every successful trial, including the first one.

### Sufficient row periods

Suppose $q=Q(5,3)$ and $u=Q(4,q)$ exist. At order $m=u+5$ we have $s=q-1$ and $J(4,s)=u-1$. Since $J(4,2)=3$, left distributivity gives

$$
V(4)=J(4\star 5,2)\le J(4\star 5,3)=J(4,s)=u-1.
$$

The right side is below $m$, so the inequality is strict. Also $s\ge 5$ implies $u\ge q\ge 6$. Projection gives a hit at $u-1$. Thus the first hit satisfies $v+3\le n < u$ by the necessary bound. This is the implication used by [`bound103`](lean/Results.lean).

There is also a criterion using only row 1. Suppose $a=Q(1,5)$ and $b=Q(1,a)$ exist. At order $b+5$, $r=a-1$ and $J(4,r)=J(1,r)=b-1$. Since $s < J(5,3)=r$, we get $J(4,s)+(r-s)\le b-1$. Hence $q=s+1$ and $u=J(4,s)+1$ exist with $u+(a-q)\le b$. See [`first_row_suffices`](lean/LaverEnd.lean).

## Counting transitions

The [cost proof](lean/Clock.lean) counts stack moves on the first pair $a,a$ of a winning trial. For $a < N$ this pair expands to $a$ copies of $x=a+1$. The machine reduces $x,x$ at least once, and at least twice if $2a\ge N+2$.

To see why, let $y=x \star x$ be the first result. Each further multiplication by $x$ increases the accumulator until it reaches $N$. This consumes at most $N-y$ more copies. Popping $N$ then exposes another pair $x,x$ provided $a-2\ge N-y+2$. For $x < N$ this follows from $y\ge a+2$ and $2a\ge N+2$. For $x=N$ it follows from $y=N$ and $a\ge 4$.

For $a+d\le N$ and $2d+2\le N$, all $d$ rows from $N-d$ to $N-1$ satisfy the doubling condition. Starting from the one pop needed for $N,N$, the cost bound doubles at each of these rows and cannot decrease as the row index falls to $a$. This gives at least $2^d$ moves (`Spec.longPair`). Both stacks start with a repeated entry $a\le 6$. The successful order $m$ is at least 5, so $N\ge 32$. Taking $d=N/2-1=2^{m-1}-1$ gives $a+d\le N$ and $2d+2=N$. Every stack move costs at least one transition. The initial transitions make the physical time strictly greater than $2^d=C(m)$.

[TMFinite](lean/TMFinite.lean) proves that the list tape and integer-indexed tape models agree on whether a machine halts after exactly $k$ transitions, for every $k$. [BusyBeaver](lean/BusyBeaver.lean) takes the maximum over all total tables of the given dimensions that halt from blank, with value 0 if none halt. The [finite maximum argument](lean/Maximum.lean) uses uniqueness of the halting time and does not require deciding which machines halt. Thus the halting time of either table, when it exists, is at most the corresponding maximum.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies only to maxilism's original contributions. See [sources](README.md#sources).
