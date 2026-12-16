# Runtime of the 899-state Berkeley diagonal

Let $`A`$ be the closed Berkeley sentence supplied in this packet, $`T=\mathrm{ZF}+A`$, $`t=2^{65536}`$, and $`N_A=D_A^t(0)`$ for the archived cumulative proof-and-two-counter worker. Assume arithmetic $`\Sigma^0_1`$-soundness (arithmetic 1-consistency) of $`T`$ and the audited ZF interpretation of its four ZF components, first-order rules, and two-counter halting target. The binary table of SHA-256 `0b3940b6d6d25b1afc6cd99465de107d1470ebc642c92784059c01bee992e8b9` halts from blank, with

```math
\mathrm{BB}(899)\;\ge\;\mathrm{runtime}(M_{899})\;\ge\;30{,}016{,}209{,}649+547(N_A+1).
```

Here the digest covers compact JSON transition rows. [Binary table](../data/table.json.gz) · [Recorded physical constants](bound.json)

## Why the computation terminates

At each standard finite stage $`n`$, the theorem and program generators make finite lists, retaining multiplicities. A closed halting formula $`H(P)`$ for an eligible two-counter program contributes its actual run length $`t(P)`$ when its syntax equals a generated theorem. Under the stated interpretation, $`T`$ proves for each such $`P`$ that $`H(P)`$ implies an arithmetical assertion asserting the existence of a finite halting trace. Arithmetic 1-consistency makes that assertion true whenever a proof yields $`H(P)`$. Each selected simulation therefore terminates. The unmatched cases perform a finite syntax check. The outer successor gives $`D_A(n)=n+1+\sum t(P)`$, where the sum is over all matched occurrence pairs. Induction through $`t`$ iterations supplies the ground Scott numeral $`N_A`$. Arithmetic soundness is needed only for halting assertions actually proved along this run. The separate Berkeley-axiom argument identifies the encoded $`A`$ with the intended choiceless cardinal assertion. [Worker source](../source/worker.lam) · [Axiom and interpretation](../source/axiom/)

The source comparison is beta-only, with the closed fixed point and standard clock held opaque. Substituting them back preserves equality. It identifies the optimized numerical operand with the cumulative worker, and the outer walker has the exact form $`Y(\lambda w\,n.n\,w\,I)`$. Reader compilation, whole-word consumption and receiver simulation realize this source on the tape of the specified table. The walker visits the numeral once at zero, and at a successor it forces a demand before recursively visiting its predecessor. This yields $`N_A+1`$ disjoint demands and reaches the singleton terminal tree, which clears the tape and halts. [Optimized source](../source/optimized.blc) · [Reference source](../source/reference.blc) · [Observer checks](../checks/observer.py)

## Disjoint intervals in the physical run

| Interval | Certified binary moves |
| --- | ---: |
| Blank start to first evaluator entry, global state 854 | 11,489,221,436 |
| From that entry through completed dispatcher return 132 | 18,520,944,410 |
| After return 132 through the first walker entry | At least $`7(863532-132)=6,043,800`$ |
| The marked demands, including the final zero demand | At least $`547(N_A+1)`$ |
| Terminal halt | 3 |

The writer leaves exactly 77,962 paired cells at head +13,634 and blank exterior. Replaying all 102 receiver arms and 70 local windows binds the table to the verified clean dispatcher. Each of the first 132 returns was checked against a whole-tape contraction. The symbolic continuation consumes all 6,816 payload bits in order and reaches the first walker before executing the first marked demand. Its 863,532 returns include the measured 132, so exactly 863,400 unmeasured prefix returns receive the seven-move lower bound. Each marked demand then requires 31 K returns (at least seven moves each) and 30 S returns (at least eleven each), giving $`31\cdot7+30\cdot11=547`$. Other transitions between demands can only increase the total. The final three moves occur after the last demand's return. Thus the constant is $`11{,}489{,}221{,}436+18{,}520{,}944{,}410+6{,}043{,}800+3=30{,}016{,}209{,}649`$. [Receiver](../data/receiver.json) · [Arithmetic check](../checks/bound.py) · [Published dispatcher and observer argument](https://github.com/maxilism/busy-beaver-research/blob/bcaf09872b207363f5705fe0d26b59c8dc350ff0/support/verification/bb-x-2/zfc-diagonal-milestones/proof.md)

## A finite comparison at the standard clock

Write $`D`$ for the same worker with the added axiom omitted, $`x_i=D^i(0)`$, $`y_i=D_A^i(0)`$ and $`E_0=1`$, $`E_{j+1}=2^{E_j}`$. The following estimates use the stage-154 target proof for $`P=[\mathrm{INC\_SWAP}(0)]`$, a one-instruction program with $`t(P)=1`$. Its closed target will be denoted by $`H`$. Its formula-generation height is 54. The K axiom $`H\to(H\to H)`$ is admitted by stage 55. Carrying it to stage 154 and applying modus ponens with $`H`$ produces $`H\to H`$ at stage 155. Subsequent stages retain that occurrence.

For $`n\ge155`$ each occurrence of $`H`$ gives two distinct occurrences in the next theorem list, one by carry and one as the second premise of modus ponens with the retained $`H\to H`$. Source callbacks enumerate occurrences independently. Their branch labels and parent positions distinguish the resulting histories. With one $`H`$ present at stage 155, there are at least $`2^{n-155}`$ copies at stage $`n`$. The cumulative program list includes $`P`$, so $`D(n)\ge n+1+2^{n-155}`$. The same proof applies to $`D_A`$. In particular $`x_{155}\ge155`$. For $`b_j=x_{155+j}-155`$ one has $`b_1\ge2`$ and $`b_{j+1}\ge2^{b_j}`$. Thus $`x_t\ge155+E_{t-155}`$.

For the Berkeley-specific difference, label the new axiom occurrence at stage zero. The theorem constructor embeds each base history into the extended enumeration, including both parents of modus ponens and all carries. The height of $`A`$ is 80, so $`H\to(A\to H)`$ is available by stage 81. Twice applying modus ponens with the old stage-154 $`H`$ and the labelled $`A`$ yields an extra $`H`$ at stage 156. Doubling descendants of this extra copy preserves the label and separates them from every embedded base history. Therefore $`D_A(n)-D(n)\ge 2^{n-156}`$ for $`n\ge156`$. Each worker has slope at least one on integers: all proof and program occurrences persist, and the initial accumulator grows by one. The old stage-154 positive match gives $`x_{155}\ge156`$. For every $`i\ge155`$, $`x_i\ge156+i-155`$, so the comparison telescopes to

```math
N_A-x_t\ge\sum_{i=155}^{t-1}2^{x_i-156}\ge2^{t-155}-1.
```

In particular $`N_A\ge t+2\uparrow\uparrow(t-155)>2\uparrow\uparrow\uparrow4`$, since $`2^{t-155}-1\ge t-155`$ and $`t-155>65536`$. These compare the finite numerical operands. The wiki's conditional 1,216-state bound uses a separate representative $`f_{\rm PTO(T)}`$ at $`2\uparrow\uparrow\uparrow5`$. A comparison with that stated value requires a finite link to its particular definition. [Wiki conditional table](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=12468#Conditional_Champions) · [Wiki convention](https://wiki.bbchallenge.org/w/index.php?title=Measuring_large_numbers&oldid=12460)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers maxilism’s original contributions to the proofs, controllers, packed tables and verifiers. [Component credits and licenses](../LICENSE).
