# Runtime of the 840-state Berkeley diagonal

maxilism

Let $`A`$ be the closed Berkeley sentence supplied in this packet, $`T=\mathrm{ZF}+A`$, $`t=2^{65536}`$, and $`N_A=D_A^t(0)`$ for the archived cumulative proof and two-counter worker. Assume arithmetic $`\Sigma^0_1`$-soundness (arithmetic 1-consistency) of $`T`$ and the audited choice-free ZF interpretation of its four ZF components (extensionality congruence, Foundation, Separation, and Glazer's closure/collection schema), first-order rules, and two-counter halting target. The binary table of SHA-256 `86ecd0f5795faf781e5f3a532843332e25121a09af2c0e2946b65562f4bb7d38` halts from blank, with

```math
\mathrm{BB}(840)\ \ge\ \mathrm{runtime}(M_{840})\ \ge\ 25{,}823{,}274{,}501 + 547(N_A+1).
```

Here the digest covers compact JSON transition rows. [Binary table](../data/table.json.gz) · [Recorded physical constants](bound.json)

## Why the computation terminates

At each standard finite stage $`n`$, the theorem and program generators make finite lists, retaining multiplicities. A closed halting formula $`H(P)`$ for an eligible two-counter program contributes its actual run length $`t(P)`$ when its syntax equals a generated theorem. Under the stated interpretation, $`T`$ proves for each such $`P`$ that $`H(P)`$ implies an arithmetical assertion asserting the existence of a finite halting trace. Arithmetic 1-consistency makes that assertion true whenever a proof yields $`H(P)`$. Each selected simulation therefore terminates. The unmatched cases perform a finite syntax check. The outer successor gives $`D_A(n)=n+1+\sum t(P)`$, where the sum is over all matched occurrence pairs. Induction through $`t`$ iterations supplies the ground Scott numeral $`N_A`$. Arithmetic soundness is needed only for halting assertions actually proved along this run. The separate axiom document identifies the encoded $`A`$ with the intended choiceless cardinal assertion. [Worker source](../source/worker.lam) · [Axiom and interpretation](../source/axiom/README.md)

The source comparison is beta-only (`eta=False`), with the closed fixed point and standard clock held opaque. Substituting them back preserves equality. It identifies the optimized numerical operand with the cumulative worker, and the outer walker has the exact form $`Y(\lambda w\,n.n\,w\,I)`$. Reader compilation, whole-word consumption and receiver simulation realize this source on the tape of the specified table. The walker visits the numeral once at zero, and at a successor it forces a demand before recursively visiting its predecessor. This yields $`N_A+1`$ disjoint demands and reaches the singleton terminal tree, which clears the tape and halts. [Optimized source](../source/optimized.blc) · [Reference source](../source/reference.blc) · [Observer checks](../checks/observer.py)

## Disjoint intervals in the physical run

| Interval | Certified binary moves |
| --- | ---: |
| Blank start to first evaluator entry, global state 795 | 9,071,466,706 |
| From that entry through completed dispatcher return 132 | 16,747,180,610 |
| After return 132 through the first walker entry | At least $`7(661158-132)=4,627,182`$ |
| The marked demands, including the final zero demand | At least $`547(N_A+1)`$ |
| Terminal halt | 3 |

The writer leaves exactly 68,912 paired cells at head +12,276 and blank exterior. Replaying all 102 receiver arms and 70 local windows binds the table to the verified clean dispatcher. Each of the first 132 returns was checked against a whole-tape contraction by two independent implementations (continuous blank-to-return-132 C++17 replay and eight-cell block C99 replay from handoff). The symbolic continuation consumes all 6,137 payload bits in order and reaches the first walker before executing the first marked demand. Its 661,158 returns include the measured 132, so exactly 661,026 unmeasured prefix returns receive the seven-move lower bound. Each marked demand then requires 31 K returns (at least seven moves each) and 30 S returns (at least eleven each), giving $`31\cdot 7+30\cdot 11=547`$. Other transitions between demands can only increase the total. The final three moves occur after the last demand returns. Adding the intervals gives $`9{,}071{,}466{,}706+16{,}747{,}180{,}610+4{,}627{,}182+3=25{,}823{,}274{,}501`$. [Receiver](../data/receiver.json) · [Arithmetic check](../checks/bound.py) · [Published dispatcher and observer argument](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/zfc-diagonal-milestones/proof.md)

## A finite comparison at the standard clock

Write $`D`$ for the same worker with the added axiom omitted, $`x_i=D^i(0)`$, $`y_i=D_A^i(0)`$ and $`E_0=1`$, $`E_{j+1}=2^{E_j}`$. The following estimates use the stage-154 target proof for $`P=[\mathrm{INC\_SWAP}(0)]`$, a one-instruction program with $`t(P)=1`$. Its closed target is denoted $`H`$. Its formula-generation height is 54. The K axiom $`H\to(H\to H)`$ is admitted by stage 55. Carrying it to stage 154 and applying modus ponens with $`H`$ produces $`H\to H`$ at stage 155. Subsequent stages retain that occurrence.

For $`n\ge 155`$ each occurrence of $`H`$ gives two distinct occurrences in the next theorem list, one by carry and one as the second premise of modus ponens with the retained $`H\to H`$. Source callbacks enumerate occurrences independently. Their branch labels and parent positions distinguish the resulting histories. With one $`H`$ present at stage 155, there are at least $`2^{n-155}`$ copies at stage $`n`$. The cumulative program list includes $`P`$, so $`D(n)\ge n+1+2^{n-155}`$. The same proof applies to $`D_A`$. In particular $`x_{155}\ge 155`$. For $`b_j=x_{155+j}-155`$ one has $`b_1\ge 2`$ and $`b_{j+1}\ge 2^{b_j}`$. Thus $`x_t\ge 155+E_{t-155}`$.

For the axiom-specific difference, label the new axiom occurrence at stage zero. The theorem constructor embeds each base history into the extended enumeration, including both parents of modus ponens and all carries. The height of $`A`$ is 80, so $`H\to(A\to H)`$ is available by stage 81. Carrying that implication to stage 154 and twice applying modus ponens with the old stage-154 $`H`$ and the labelled $`A`$ yields an extra $`H`$ at stage 156. Doubling descendants of this extra copy preserves the label and separates them from every embedded base history. Therefore $`D_A(n)-D(n)\ge 2^{n-156}`$ for $`n\ge 156`$. Each worker has slope at least one on integers because all proof and program occurrences persist and the initial accumulator grows by one. The old stage-154 positive match gives $`x_{155}\ge 156`$. For every $`i\ge 155`$, $`x_i\ge 156+i-155`$, so the comparison telescopes to

```math
N_A-x_t\ \ge\ \sum_{i=155}^{t-1}2^{x_i-156}\ \ge\ 2^{t-155}-1.
```

In particular $`N_A\ge t+2\uparrow\uparrow(t-155)>2\uparrow\uparrow\uparrow 4`$, since $`2^{t-155}-1\ge t-155`$ and $`t-155>65536`$. These compare the finite numerical operands. The wiki conditional 1,216-state bound uses a separate fast-growing representative at $`2\uparrow\uparrow\uparrow 5`$, and a direct comparison with that representative requires a separate finite link. [Wiki conditional table](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=12468#Conditional_Champions)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
