# Eight-entry 1-Y and the short-BM4 radix card game

Let $`V=(1,2,2,5,3,4,7,4)`$. Start Yukito’s full-block 1-Y game at copy count $`n`$ and increase the count after each move. For every natural number $`n`$, the word reaches the empty word after strictly more than $`F_{\Lambda^\omega}(n)`$ moves. Here $`\Lambda`$ is the order type of the generated numerical short-BM4 order. The fundamental sequences in the card rules specify the numerical function. [Eight-entry proof](native/proof.md) · [Card rules and conventions](cards/README.md)

| Starting position | Quantity at input $`n`$ | Result for every $`n\ge 0`$ |
|---|---|---|
| Eight-entry word $`V`$ | Number of expansions to the first empty word | Strictly exceeds $`F_{\Lambda^\omega}(n)`$ |
| Radix card game, one opening tile and $`n`$ beads | Beads on the first empty stack | Exactly $`y=F_{\Lambda^\omega}(n)`$, after at least $`y+1`$ turns |
| Six-entry word $`(1,2,2,5,3,5)`$ | Number of expansions to the first empty word | Strictly exceeds $`F_{\Lambda\cdot\varepsilon_0}(n)`$ |

The comparison for the eight-entry word is against the card game’s **bead count**. At $`n=0`$ the card game finishes in four turns with one bead. The native word needs at least eight moves because a move can shorten it by at most one entry. For positive inputs its suffix $`(3,4,7)`$ represents an additional BM4 digit. On a successor carry the first copy supplies an adequate header and the second realizes the operation for the next digit. [Successor carry](native/carry.md) · [Native forest comparison](native/forest.md) · [Six-entry proof](lift/six-entries.md)

The all-input results use the published 1-Y well-ordering and local Lean lemmas on prefix visits, numerical evaluation and arbitrary-copy forest covers. The eight-entry comparison and the identification of the card score are paper proofs. [Lean components and build instructions](components.md) · [Card ordinal calculation](cards/ordinal.md)

## Reproduction

Run `./verify.sh` with Python 3.10 or newer and Node.js 18 or newer. The command verifies the file manifest and all component source hashes, compares the native openings and shifted cuts, and checks card play against a recursive evaluator. Run `./verify.sh --full` for the remaining finite checks, including comparisons of forest parent coordinates and marked-token copies. Both commands run offline.

To play the four-turn radix example, run `python3 -IB cards/play.py 0 --turns 4`. To reproduce the first two cuts of the six-entry word, run `node examples/trace.cjs 1 2`. The finite tests run the bundled [full-block implementation](one-y.cjs). [Native checks](native/check.cjs) · [Card checks](cards/check.py) · [Component source hashes](component-hashes.json)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to the project’s original proofs, game implementations and verifiers. The upstream definitions and theorems have their own attribution and terms. [Sources](SOURCES.md)
