# A 519-bit lambda term above Loader's number

maxilism

The closed [519-bit term](loader-519.blc) has exactly one β-normal form, the Church numeral $\lambda f.\lambda x.f^d x$ with $d>D^5(99)$. Here $D^5(99)$ is Loader's number, the value of [Ralph Loader's program](https://djm.cc/bignum-results.txt) `loader.c` with unbounded integers. The normal form has $5d+6$ bits. [Lean checks the whole statement](lean/Main.lean), from the bits of the term to the syntax tree of the C program.

```text
0100010101011010100001010101100000000101111001011000000110000001100000000001010111110100101111111110
1000000101111111110011010010000000101111111111111110000111100001111110011101001011111111111011010000
1011111111100000000001010101011111100010010111111111111111100111110101111111110000000100111000000001
1111111011110001001011111000011110110011000110011001100000100111011000000101010101110001000000001011
1101111111101111110010101111110111111000001000000110110011111000000110110010111101101000001101000001
0100000011100111010
```

The encoding is John Tromp's binary lambda calculus. `00` starts an abstraction, `01` starts an application, and $i$ ones followed by a zero stand for the variable bound by the $i$-th enclosing abstraction. The [named listing](loader-519.lam) compiles to the same bits.

The construction is hzyhhzy's Free Return from the [208-state machine](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208). The term shortens their [λ program](https://github.com/hzyhhzy/busy-beaver-results/blob/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/program.lam), which has 952 bits as written and iterates a counter with more growth calls. The arithmetic calculus and the method for extracting bounds from its proofs are also hzyhhzy's.

For comparison, the [Loader term in Tromp's AIT repository](https://github.com/tromp/AIT/blob/fb966a9b749bd09dd0ad5e2fae0cb344d3ae2a42/fast_growing_and_conjectures/loader.lam) has 1,130 bits. It adapts the [1,193- and 1,187-bit terms](../coc-1193-zfc-1385-2340/) in this repository.

## Theorem

```lean
theorem loader519 : ∃ t : E, encode t = bits text ∧ text.length = 519 ∧ closedAt 0 t = true ∧
    ∃ n d : Nat, (∀ (o : Bool) (m : Int), CSource.CReturns o m ↔ m = n) ∧ n < d ∧
      (∀ u, (Many t u ∧ redexFree u = true) ↔ u = church d) ∧ (encode (church d)).length = 5*d+6
```

`text` is the list of the 519 bits. `Many` is any number of textbook β-steps, and `redexFree` says that no subterm has the form $`(\lambda.t)\,u`$. `CReturns o m` says that `loader.c` returns `m`. C leaves the order of evaluation of operands and arguments open. The flag `o` selects left to right or right to left throughout the run. The theorem does not cover mixed orders. In `loader.c` no operand or argument uses a value that a neighbouring one changes, so they give the same result. The integers are unbounded as in [rule 7 of the contest](https://djm.cc/bignum-rules-posted.txt).

The theorem uses the axioms `propext`, `Classical.choice` and `Quot.sound`. The definitions that give it meaning are in [Textbook.lean](lean/Textbook.lean), [Bits.lean](lean/Bits.lean), [NBeta.lean](lean/NBeta.lean) and [CSource.lean](lean/CSource.lean). The type `E` of terms with de Bruijn indices is in hzyhhzy's module Head. CSource.lean contains the rules for the C subset that the program uses. The [proof outline](PROOF.md) explains the argument and maps it to the files.

## Verify

Run from this directory with Python 3.10 or later.

```sh
sh verify.sh
sh verify.sh --contest
sh verify.sh --lean
```

The first command works offline in under a second. It decodes the bits, checks closure and size, compiles the listing, compares the bits and the statement above with the Lean files, and checks the outer iteration. It also reduces the driver on the inputs 0, 1 and 2 to the numerals 0, 1 and 256.

The second command downloads the contest results page and compares the syntax tree of `loader.c` with the one in CSource.lean.

The third command needs Lean 4.36.0 on the path, in Elan, or as `LEAN=/path/to/lean`. It downloads 32 modules by hzyhhzy at a fixed commit, checks their [SHA-256 digests](upstream.sha256), and replaces five lemma names in them that Lean 4.36.0 has renamed. Then it builds 87 modules with warnings as errors and checks the axioms of 12 theorems. This takes about a minute with the default of two processes. Use `--jobs N` to change that number and `--upstream DIR` for a local copy of their repository. `--replay` also sends every module through Lean's `leanchecker`.

The scripts cannot judge what the statement means. For that, read Main.lean, the definitions it uses and the evaluation rules in CSource.lean.

## Files

| File | Content |
|---|---|
| [loader-519.blc](loader-519.blc) | The 519 bits |
| [loader-519.lam](loader-519.lam) | Named listing with comments |
| [PROOF.md](PROOF.md) | Proof outline and guide to the Lean files |
| [lean/](lean/) | 67 Lean modules |
| [verify.py](verify.py), [contest.py](contest.py) | The checks above |
| [upstream.sha256](upstream.sha256) | Digests of the downloaded modules |

## Sources

The [Lean project for the 208-state machine](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/lean) by hzyhhzy supplies the well-foundedness of the call tree, the calculus and the elimination of extensionality. Eight files here end in `.lean.in`. They adapt modules of that project. In them, a line `-- @use M a b` stands for lines `a` to `b` of the downloaded module `M`. The license of this repository covers the original contributions only.

`loader.c` is by Ralph Loader and comes from the results page of the Bignum Bakeoff contest run by David Moews.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
