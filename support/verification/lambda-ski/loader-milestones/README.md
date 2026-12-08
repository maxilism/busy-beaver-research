# Binary lambda terms for Loader's number and a larger diagonal

maxilism

The [1,508-bit term](coc-1508.blc) has a full β-normal form larger than Loader’s number. It uses **289 fewer input bits** than the 1,797-bit construction listed in the binary lambda calculus table. The [1,542-bit term](coc-1542.blc) exceeds the larger threshold $\delta(2\uparrow\uparrow\uparrow 5)$ for the same CoC diagonal $\delta$. Its full normal form is strictly larger than the first term’s. [Published table, revision 10042](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=10042) · [1,797-bit program](https://codegolf.stackexchange.com/questions/176966/golf-a-number-bigger-than-loaders-number/274634#274634)

| Closed BLC input | Iterations of $\delta$ from 2 | Exact output size in BLC bits |
|---|---|---|
| [1,508 bits](coc-1508.blc) | 16 | $5\delta^{16}(2)+6$ |
| [1,542 bits](coc-1542.blc) | $B\ge 2^{2\uparrow\uparrow\uparrow 5}$ | $5\delta^B(2)+6$ |

Each file uses Tromp’s binary lambda calculus. An abstraction costs `00`, an application costs `01`, and a de Bruijn variable of one-based index $k$ costs $k$ one bits followed by a zero. The line-ending in the text file is framing. The $BB_\lambda$ score is the bit length of the full β-normal form of a closed term.

## Normal-form size

The function $\delta(n)$ sums the leaf counts of the subjects of all judgments produced at stage $n$ of the strict Church-style Calculus of Constructions enumerator in the empty context. Distinct derivations contribute separately. For each of the two files, the source proof gives the ordinary β-normal form of $U\,f\,x$ as $f^N(x)$ for fresh, distinct variables $f,x$. Its callback proof covers every finite stage and its β-conversion check connects the readable enumerator to the exact 1,472-bit worker. The [first driver](coc-1508.blc) iterates the worker 16 times. The [second](coc-1542.blc) iterates it $B$ times. [Source proof](../../bb-x-2/diagonal-milestones/OBSERVER.md#the-raw-coc-source-yields-the-required-open-normal-form) · [Iteration count and growth](../../bb-x-2/diagonal-milestones/CLOCK.md)

For $N\ge2$ the open result also determines the closed β-normal form. Standard head reduction of $U$ must reach an abstraction, since $U$ is closed and its application has a head normal form. After supplying the fresh $f$, the remaining function must again head-reduce to an abstraction. Otherwise its head would be $f$, and applying it to $x$ would leave $x$ as the last direct operand of $f$. The target $f^N(x)$ has a single direct operand, $f^{N-1}(x)$, distinct from $x$. Thus $U$ exposes two abstractions. Normalizing their body under fresh binders gives exactly $\lambda f.\lambda x.f^N(x)$. The two binders cost four bits, the terminal variable costs two, and each occurrence of $f$ together with its application costs five.

Let $L$ be the result of the five nested calls in Loader’s original program from 99. The first call fits below $\delta^3(2)$. Each later call, including its accumulated records, fits within three further iterates. This gives $L<\delta^{15}(2)<\delta^{16}(2)$. For the larger driver, put $X=2\uparrow\uparrow\uparrow5$. The nondecreasing stage sums satisfy $\delta(m)\ge m+1$ for $m\ge2$. Hence the orbit from 2 after $B-2$ iterations has already reached at least $B>X$. The next two iterations produce a value strictly greater than $\delta(X)$. The same strict growth proves $\delta^B(2)>\delta^{16}(2)$. [Finite translation](../../bb-x-2/diagonal-milestones/loader-translation.md) · [Stateful accumulator bound](../../bb-x-2/diagonal-milestones/loader-accumulator.md) · [Original Loader program](https://github.com/rcls/busy/blob/82d729e4f9d251ffd568d6db5c60a75d09f8c260/pure.c)

## Verification

Run `sh verify.sh` with Python 3.10 or later. The checker validates the lengths and SHA-256 digests of the two input bitstreams, parses both as closed terms, checks the exact worker against its readable source, and checks the two outer iteration schedules by β-conversion with the worker held as a variable. Small executions of the actual worker reproduce leaf totals 0, 1, 7 and 97 at stages 0 through 3. The argument above gives the full normal-form sizes. The common source and proof code ships in the [sibling package](../../bb-x-2/diagonal-milestones/).

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
