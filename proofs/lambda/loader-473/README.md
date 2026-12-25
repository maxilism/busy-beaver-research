# A 473-bit lambda term above Loader's number

maxilism

The closed [473-bit term](loader-473.blc) has exactly one β-normal form, the Church numeral $\lambda f.\lambda x.f^d x$ with $d>D^5(99)$. Here $D^5(99)$ is Loader's number, the value of [Ralph Loader's program](https://djm.cc/bignum-results.txt) `loader.c` with unbounded integers. The normal form has $5d+6$ bits. [Lean checks the whole statement](lean/Main.lean), from the bits of the term to the syntax tree of the C program.

```text
0100010101011010100001010101100000000101000110000101010101100010010111111000001011111100111100000011
0110110111100001111100000010111101100101111110110100101110000000000001100000000100000011100101011110
1001011111111101000011111110010000011111111111111000011100001111100111010000101111111000000001010101
0101111111101010010101011111111111111001111010110011111010000010000000000011110001001111010010101100
0001011010011001011000111111111101001101000001000001010100000011100111010
```

The encoding is John Tromp's binary lambda calculus. `00` starts an abstraction, `01` starts an application, and $i$ ones followed by a zero stand for the variable bound by the $i$-th enclosing abstraction. The [named listing](loader-473.lam) compiles to the same bits.

The construction is hzyhhzy's Free Return from the [208-state machine](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208). The term shortens their [λ program](https://github.com/hzyhhzy/busy-beaver-results/blob/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/program.lam), which has 952 bits as written and iterates a counter with more growth calls. The arithmetic calculus and the method for extracting bounds from its proofs are also hzyhhzy's.

The term is 38 bits shorter than the [511-bit term](../loader-511/) of this repository. A row stores an extender that runs the row's own call on its saved table followed by another table, and a return passes its copy of the current table to the extender of the acting row. The scan of the lookup compares two towers and needs no condition on the labels, so the driver runs 16 times from 2. A call with counter $n$ starts an accumulator at $n^n$ and raises it from $m$ to $m^n$ at each rejected return. A return copies the table with the multiplier $n$ and takes the accumulator as its counter, so a fresh label $nx$ with $x<n$ lies below the labels that the return creates. The guard of a return asks that the sum of the tag and the image of the birth label $i$ be below $3i$. On every table that occurs, a tag is the birth label or at least three times that label, so the guard holds exactly when the sum is $2i$. Then the start value $`x\,(\lambda a.\lambda b.\,b)\,P\,x`$ of the lookup, with $P$ from the guard, is $x$ for $x<i$ and $nx$ for $x\ge i$. The [proof outline](PROOF.md) explains the changes.

| Part of the term | 511 bits | 473 bits |
|---|---:|---:|
| Calls, growth and rows | 157 | 166 |
| Guard of a return | 42 | 52 |
| Return and copy | 95 | 56 |
| Start value of the lookup | 27 | 19 |
| Scan of the lookup | 111 | 105 |
| Outer iteration | 37 | 36 |
| Rest of the driver | 42 | 39 |
| Total | 511 | 473 |

For comparison, the [Loader term in Tromp's AIT repository](https://github.com/tromp/AIT/blob/fb966a9b749bd09dd0ad5e2fae0cb344d3ae2a42/fast_growing_and_conjectures/loader.lam) has 1,130 bits. It adapts the [1,193- and 1,187-bit terms](../coc-1193-zfc-1385-2340/) in this repository.

## Theorem

```lean
theorem loader473 : ∃ t : E, encode t = bits text ∧ text.length = 473 ∧ closedAt 0 t = true ∧
    ∃ n d : Nat, (∀ (o : Bool) (m : Int), CSource.CReturns o m ↔ m = n) ∧ n < d ∧
      (∀ u, (Many t u ∧ redexFree u = true) ↔ u = church d) ∧ (encode (church d)).length = 5*d+6
```

`text` is the list of the 473 bits. `Many` is any number of textbook β-steps, and `redexFree` says that no subterm has the form $`(\lambda.t)\,u`$. `CReturns o m` says that `loader.c` returns `m`. C leaves open the order in which the operands of a binary operator and the arguments of a call are evaluated. The flag `o` selects left to right or right to left for all of them throughout the run. Comma, conditional and logical operators keep their fixed order. The theorem does not cover mixed orders. The integers are unbounded as in [rule 7 of the contest](https://djm.cc/bignum-rules-posted.txt).

The theorem uses the axioms `propext`, `Classical.choice` and `Quot.sound`. The definitions that give it meaning are in [Textbook.lean](lean/Textbook.lean), [Bits.lean](lean/Bits.lean), [NBeta.lean](lean/NBeta.lean) and [CSource.lean](lean/CSource.lean). The type `E` of terms with de Bruijn indices is in hzyhhzy's module Head. CSource.lean contains the rules for the C subset that the program uses. The [proof outline](PROOF.md) explains the argument and maps it to the files.

## Verify

Run from this directory with Python 3.10 or later.

```sh
sh verify.sh
sh verify.sh --contest
sh verify.sh --lean
```

The first command works offline in under a second. It decodes the bits, checks closure and size, compiles the listing, compares the bit file with Bits.lean and the theorem printed above with Main.lean, and checks that the driver is applied 16 times to 2. It also reduces the driver on the inputs 0, 1 and 2 to the numerals 0, 1 and 256.

The second command downloads the contest results page and compares the syntax tree of `loader.c` with the one in CSource.lean.

The third command needs Lean 4.36.0 on the path, in Elan, or as `LEAN=/path/to/lean`. It downloads 32 modules by hzyhhzy at a fixed commit, checks their [SHA-256 digests](upstream.sha256), and replaces five lemma names in them that Lean 4.36.0 has renamed. Then it builds 91 modules with warnings as errors and checks the axioms of 12 theorems. This takes about a minute with the default of two processes. Use `--jobs N` to change that number and `--upstream DIR` for a local copy of their repository. `--replay` also sends every module through Lean's `leanchecker`.

The scripts cannot judge what the statement means. For that, read Main.lean, the definitions it uses and the evaluation rules in CSource.lean.

## Files

| File | Content |
|---|---|
| [loader-473.blc](loader-473.blc) | The 473 bits |
| [loader-473.lam](loader-473.lam) | Named listing with comments |
| [PROOF.md](PROOF.md) | Proof outline and guide to the Lean files |
| [lean/](lean/) | 71 Lean modules |
| [verify.py](verify.py), [contest.py](contest.py) | The checks above |
| [upstream.sha256](upstream.sha256) | Digests of the downloaded modules |

## Sources

The [Lean project for the 208-state machine](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/lean) by hzyhhzy supplies the well-foundedness of the call tree, the calculus and the elimination of extensionality. Nine files here end in `.lean.in`. They adapt modules of that project. In them, a line `-- @use M a b` stands for lines `a` to `b` of the downloaded module `M`. The license of this repository covers the original contributions only.

`loader.c` is by Ralph Loader and comes from the results page of the Bignum Bakeoff contest run by David Moews.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
