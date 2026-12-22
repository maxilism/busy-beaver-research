# A 511-bit lambda term above Loader's number

maxilism

The closed [511-bit term](loader-511.blc) has exactly one β-normal form, the Church numeral $\lambda f.\lambda x.f^d x$ with $d>D^5(99)$. Here $D^5(99)$ is Loader's number, the value of [Ralph Loader's program](https://djm.cc/bignum-results.txt) `loader.c` with unbounded integers. The normal form has $5d+6$ bits. [Lean checks the whole statement](lean/Main.lean), from the bits of the term to the syntax tree of the C program.

```text
0100010101101000010101011000000001011110010110000001100000011000000000010101111101001011111111101000
0001011111111100110100100000001011111111111111100001111000011111100111010010111111111110110100001011
1111111000000000010101010101111111111111111001111101011111111100111111010000111011001011101000000001
1111111011110000010010101111100011100110111010011001100000100111011000000101010101110001000000001011
1101111111101111110010111111011111100000100111110000001101100101111011010000011010000010100000011100
11100111010
```

The encoding is John Tromp's binary lambda calculus. `00` starts an abstraction, `01` starts an application, and $i$ ones followed by a zero stand for the variable bound by the $i$-th enclosing abstraction. The [named listing](loader-511.lam) compiles to the same bits.

The construction is hzyhhzy's Free Return from the [208-state machine](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208). The term shortens their [λ program](https://github.com/hzyhhzy/busy-beaver-results/blob/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/program.lam), which has 952 bits as written and iterates a counter with more growth calls. The arithmetic calculus and the method for extracting bounds from its proofs are also hzyhhzy's.

The term is eight bits shorter than the [519-bit term](../loader-519/) of this repository, with three changes. A return ignored its first argument and now uses it in the start value of the lookup. On every table that occurs, this argument is $`\lambda a.\lambda b.\,b`$, because the guard of a return fires only when its sum is exactly twice the birth label. A row now stores its level as a Church numeral in place of a label. Finally, the scan of the lookup works directly on these numerals. In one of its cases, the proof of the scan uses that the level is odd and that two different labels are far enough apart. Starting at 3 in place of 2 gives both. Then every counter, label and level value is a power of 3, so levels are odd and two different labels differ by a factor of at least 3. The outer numerals apply the driver 27 times to 3 in place of 16 times to 2. The [proof outline](PROOF.md) explains the changes.

| Part of the term | 519 bits | 511 bits |
|---|---:|---:|
| Start value of the lookup | 29 | 27 |
| Level stored in a row | 36 | 23 |
| Scan of the lookup | 105 | 111 |
| Outer iteration | 36 | 37 |
| Rest of the driver | 313 | 313 |
| Total | 519 | 511 |

For comparison, the [Loader term in Tromp's AIT repository](https://github.com/tromp/AIT/blob/fb966a9b749bd09dd0ad5e2fae0cb344d3ae2a42/fast_growing_and_conjectures/loader.lam) has 1,130 bits. It adapts the [1,193- and 1,187-bit terms](../coc-1193-zfc-1385-2340/) in this repository.

## Theorem

```lean
theorem loader511 : ∃ t : E, encode t = bits text ∧ text.length = 511 ∧ closedAt 0 t = true ∧
    ∃ n d : Nat, (∀ (o : Bool) (m : Int), CSource.CReturns o m ↔ m = n) ∧ n < d ∧
      (∀ u, (Many t u ∧ redexFree u = true) ↔ u = church d) ∧ (encode (church d)).length = 5*d+6
```

`text` is the list of the 511 bits. `Many` is any number of textbook β-steps, and `redexFree` says that no subterm has the form $`(\lambda.t)\,u`$. `CReturns o m` says that `loader.c` returns `m`. C leaves open the order in which the operands of a binary operator and the arguments of a call are evaluated. The flag `o` selects left to right or right to left for all of them throughout the run. Comma, conditional and logical operators keep their fixed order. The theorem does not cover mixed orders. The integers are unbounded as in [rule 7 of the contest](https://djm.cc/bignum-rules-posted.txt).

The theorem uses the axioms `propext`, `Classical.choice` and `Quot.sound`. The definitions that give it meaning are in [Textbook.lean](lean/Textbook.lean), [Bits.lean](lean/Bits.lean), [NBeta.lean](lean/NBeta.lean) and [CSource.lean](lean/CSource.lean). The type `E` of terms with de Bruijn indices is in hzyhhzy's module Head. CSource.lean contains the rules for the C subset that the program uses. The [proof outline](PROOF.md) explains the argument and maps it to the files.

## Verify

Run from this directory with Python 3.10 or later.

```sh
sh verify.sh
sh verify.sh --contest
sh verify.sh --lean
```

The first command works offline in under a second. It decodes the bits, checks closure and size, compiles the listing, compares the bit file with Bits.lean and the theorem printed above with Main.lean, and checks that the driver is applied 27 times to 3. It also reduces the driver on the inputs 0, 1 and 2 to the numerals 0, 1 and 256.

The second command downloads the contest results page and compares the syntax tree of `loader.c` with the one in CSource.lean.

The third command needs Lean 4.36.0 on the path, in Elan, or as `LEAN=/path/to/lean`. It downloads 32 modules by hzyhhzy at a fixed commit, checks their [SHA-256 digests](upstream.sha256), and replaces five lemma names in them that Lean 4.36.0 has renamed. Then it builds 88 modules with warnings as errors and checks the axioms of 12 theorems. This takes about a minute with the default of two processes. Use `--jobs N` to change that number and `--upstream DIR` for a local copy of their repository. `--replay` also sends every module through Lean's `leanchecker`.

The scripts cannot judge what the statement means. For that, read Main.lean, the definitions it uses and the evaluation rules in CSource.lean.

## Files

| File | Content |
|---|---|
| [loader-511.blc](loader-511.blc) | The 511 bits |
| [loader-511.lam](loader-511.lam) | Named listing with comments |
| [PROOF.md](PROOF.md) | Proof outline and guide to the Lean files |
| [lean/](lean/) | 68 Lean modules |
| [verify.py](verify.py), [contest.py](contest.py) | The checks above |
| [upstream.sha256](upstream.sha256) | Digests of the downloaded modules |

## Sources

The [Lean project for the 208-state machine](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/lean) by hzyhhzy supplies the well-foundedness of the call tree, the calculus and the elimination of extensionality. Eight files here end in `.lean.in`. They adapt modules of that project. In them, a line `-- @use M a b` stands for lines `a` to `b` of the downloaded module `M`. The license of this repository covers the original contributions only.

`loader.c` is by Ralph Loader and comes from the results page of the Bignum Bakeoff contest run by David Moews.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
