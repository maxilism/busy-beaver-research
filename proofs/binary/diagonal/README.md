# Four binary machines for CoC and the finite-type Z₂ diagonal

maxilism · CC BY 4.0

The 382-state CoC machine halts from blank after more transitions than Loader’s number. A 384-state machine computes a larger iterate of the same CoC diagonal. The 314- and 317-state machines implement the corresponding two iteration schedules for a finite-type diagonal using mono-typed shift-bar recursion. Classical ZFC proves halting for these two Z₂ machines. The table records lower bounds on physical binary transitions.

| Milestone | Named output $N$ | Moves from blank to first evaluator entry | Proved lower bound before halt |
|---|---|---:|---|
| CoC, 382 states | $\delta^{16}(2)$ | 17,742,906,038 | $17{,}742{,}906{,}038+4N+3$ |
| CoC, 384 states | $\delta^{B}(2)$ | 17,506,747,320 | $17{,}506{,}747{,}320+4N+3$ |
| Z₂, 314 states | $D^{16}(2)$ | 5,420,574,373 | $5{,}420{,}574{,}373+4N+3$ |
| Z₂, 317 states | $D^{B}(2)$ | 5,290,635,619 | $5{,}290{,}635{,}619+4N+3$ |

The exponent denotes function iteration. For $u(a)=a^a$ and $g(n)=u^{n}(n)$, the larger clock is $B=g^4(2)\ge 2^{2\uparrow\uparrow\uparrow5}$. For each worker its boosted result strictly exceeds that worker evaluated at $2\uparrow\uparrow\uparrow5$. The 314/382 and 317/384 rows thus record two distinct numerical milestones for each worker. The proofs compare the certified lower bounds. [Clock and growth](CLOCK.md)

## Programs and proofs

- **CoC.** The function $\delta(n)$ sums the leaf counts of all terms produced by a depth-$`n`$ strict Calculus of Constructions judgment generator in the empty context. Repeated derivations count separately. Its compact worker has 1,472 BLC bits. The documented 1,015-state comparison target is Loader's fivefold program started at 99. Accounting for its accumulator gives $\mathrm{Loader}<\delta^{15}(2)$. [Source with named binders](coc-source.json) · [Enumeration and observer](OBSERVER.md) · [Syntax translation](loader-translation.md) · [Five-call bound](loader-accumulator.md) · [Published benchmark](https://wiki.bbchallenge.org/wiki/Measuring_large_numbers)
- **Z₂.** The function $D(n)$ constructs finite simple types over the naturals and instances of zero, successor, K, S and the mono-typed recursor $\Psi_A$. It iterates the well-typed application closure $n$ times, carrying earlier entries forward, and sums ground values with multiplicity. Its 897-bit worker uses Scott naturals internally and a Church numeral at the external observer. The totality and adequacy proof covers arbitrary finite types and all finite stages. [Source with named binders](z2-source.json) · [Scott adequacy](SCOTT.md)
- **Physical cost.** The writer presents a direct SK term with a marked identity and terminal to local state 6 of the same 51-state evaluator. Its open normal form forces $N$ separate requests. Each takes four dispatcher passes. The terminal then takes three binary transitions and leaves a blank tape. [Receiver](receiver.json) · [Window and cost proof](OBSERVER.md)

## Reproduction

The four archived tables use zero-based state numbers. Each starts with `1RB` and visits states 0, 1 and 41 in that order, so its numbering differs from strict first-visit tree normal form. Each table contains four halting instructions. Three `0RZ` instructions fill writer slots that the blank-tape replay never executes. After the handoff every evaluator transition stays within the evaluator or halts. Its `0LZ` instruction is the only halt used by the blank run. The SHA-256 hashes in [the tables](champions.json) identify this exact numbering and padding.

Run the following in this directory with Python 3.10 or later. The verifier uses the standard library and runs one machine at a time.

```sh
./verify.sh
```

For one table, use e.g. `./verify.sh --only Z2-314`. The verifier checks the source and SK fragments by open β-normalization, derives the expected word, checks all 74 symbolic receiver rules against its 70 physical windows, compares all 102 relocated transitions and replays from blank through first entry. It compares the entire tape including the blank exterior. The full run also checks the finite lemmas for the Loader comparison. The proofs above establish the subsequent halts and numerical bounds.

The [four transition tables](champions.json) give both moves at every state, with zero-based destinations and `Z` denoting halt. The [BLC programs and SK certificates](certificates.json) contain a worker, sixteenfold and boosted source terms, and their shared SK fragments for each family. All driver terms use standard BLC. The CoC worker alone uses the variant with zero-prefixed variables and one-prefixed constructors. The named-source files use strings for variables, arrays headed by `lambda` for abstractions with space-separated binders and ordinary arrays for left-associated applications.
