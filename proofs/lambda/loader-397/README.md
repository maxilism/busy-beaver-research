# A 397-bit lambda term above Loader's number

maxilism

The closed [397-bit term](loader-397.blc) has exactly one reachable β-normal form. It is the Church numeral $\lambda f.\lambda x.f^d x$, where $d$ exceeds the value returned by Ralph Loader's `loader.c` under the contest's unbounded integer rules. The normal form has $5d+6$ bits. [Lean checks the statement](lean/Main.lean) from the list of bits to the syntax tree of Loader's program.

```text
0100010101011010100001010101010110000000010111100111110110000001010001100000010101100010111011111110
0001111100000010101111011111011001011111101101001011100000000101100110001111100101111010000111100001
0000011111111110000111000011111001110100001011100000000101011000000010010101111111111001111010111111
1001111101000000111111011100101011000001011101010000010000001101100011000001010100000011100111010
```

The encoding is John Tromp's binary lambda calculus. An abstraction starts with `00` and an application with `01`. A string of $i$ ones followed by a zero denotes the variable bound by enclosing abstraction number $i$, counting outward from one. The [named listing](loader-397.lam) compiles to the same bits.

## The construction

The 36-bit outer term applies a 361-bit driver 16 times starting at Church 2. A round at $O$ builds $O$ nested calls. Each growth step saves its current table in a row. A row holds a continuation, a map of labels and a label of its own. As a call visits each row in order, the map decides whether to raise the counter to a power or to enter the saved call with a longer table.

A return can lead back to a greater height. The order of the labels helps prove that the computation ends and gives a lower bound on its result. The driver builds the innermost call first, so the outermost call starts with the largest label. The first rows can then restore an earlier table without disturbing the labels needed to repeat a block of later calls. The [proof outline](PROOF.md) traces the entire first round from 2 to 256 and shows where to use one of these rows to repeat a block. It also explains how the resulting calls bound the five nested calls in Loader's program.

The term is 76 bits shorter than the [473-bit term](https://github.com/maxilism/busy-beaver-research/tree/5faf5a6eb44b81d8ae1c284fcf3ab4685a8917c2/proofs/lambda/loader-473). It tests one row at a time with its own label. The saved table is searched when copying a row on a return. The table below counts each bit once. The initial lookup value and the rest of the driver have grown.

| Part | 473 bits | 397 bits |
|---|---:|---:|
| Calls, growth and rows | 166 | 128 |
| Return test | 52 | 28 |
| Return and copy | 56 | 51 |
| Initial lookup value | 19 | 20 |
| Lookup scan | 105 | 79 |
| Outer iteration | 36 | 36 |
| Rest of driver | 39 | 55 |
| Total | 473 | 397 |

To reproduce the counts, number the bits from zero and exclude each right endpoint. The driver, call, test, return and lookup occupy nested intervals. Subtract the test from the call, the return from the test and the lookup from the return. Count the scan and the initial value separately. The rest of the driver consists of bits outside the call and lookup bits outside both the scan and the initial value.

| Bits | Driver | Call | Test | Return | Lookup | Scan | Initial value |
|---|---|---|---|---|---|---|---|
| 473 | 18:455 | 30:441 | 190:435 | 217:410 | 273:410 | 286:391 | 391:410 |
| 397 | 18:379 | 34:349 | 160:347 | 188:347 | 239:347 | 248:327 | 327:347 |

## Theorem

```lean
theorem loader397 : ∃ t : E, encode t = Audit.bits bits ∧ bits.length = 397 ∧
    decode 397 (Audit.bits bits) = some (t, []) ∧ size t = 397 ∧ closedAt 0 t = true ∧
    ∃ n d : Nat, (∀ (o : Bool) (m : Int), CSource.CReturns o m ↔ m = n) ∧ n < d ∧
      (∀ u, (Many t u ∧ redexFree u = true) ↔ u = church d) ∧ (encode (church d)).length = 5*d+6
```

`bits` is the [list of digits](lean/Raw397.lean). `Audit.bits` turns each digit into a bit. `decode` reads a term and returns the unconsumed input. `closedAt 0` means every variable is bound. `Many` allows any finite number of textbook β-steps anywhere in the term. `redexFree` says that there is no subterm of the form $`(\lambda x.M)\,N`$. The equivalence implies existence by taking $u$ equal to the stated numeral. In the other direction it gives uniqueness. The theorem does not assert that every reduction strategy terminates.

`CSource.CReturns o m` means that the [syntax tree](lean/CSource.lean) of `loader.c` returns $m$. This semantics uses unbounded signed integers and floor division under [rule 7](https://djm.cc/bignum-rules-posted.txt). The flag `o` selects one order throughout the program for operands and arguments whose order C leaves open: left to right or right to left. Commas, conditionals and short-circuit operators retain their specified order. The return values agree. Scratch state such as `r` may differ. Mixed choices are outside the statement.

[Result397](lean/Result397.lean) proves the comparison for [the arithmetic model](lean/Loader.lean). [SimD](lean/SimD.lean) transfers a return to the C semantics. [Contest](lean/Contest.lean) proves uniqueness there. The Lean theorem takes the syntax tree as given. The file comparisons below are separate checks.

## Check the proof

The complete proof takes **stock Lean 4.36.0**. Every explicit import names another module in [lean](lean/). Each module has Lean's implicit `Init` import. No Mathlib, Lake packages, project binaries or network access are needed to check the expanded sources.

### Check the term and obtain the sources

Run `sh verify.sh` to check the bits and listing offline with Python 3.10 or later. This step uses only the standard library and does not run Lean.

For the proof, first fill the 29 files marked `.lean.in`. Skip this step if you already have all 247 expanded `.lean` files. The only additional proof inputs are 19 files from [this revision of hzyhhzy's project](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/lean). The following command fetches them from GitHub into memory, checks the digests in `upstream.sha256` and writes the complete source tree to a new directory:

```sh
python3 -IBS restore.py --github ../expanded
cd ../expanded
```

To use a local copy instead, replace `--github` by the path to the directory containing `bb208/lean`. The rest of the check is offline.

`-- @use M a b` means lines $a$ through $b$ of module $M$, counting from 1. `-- @useLean` updates names of conditional lemmas. Four `-- @adapt` references apply the edits in `restore.py` to add size bounds, change the witnesses in the comprehension proof and count steps of the head evaluator. Eleven modules come entirely from references and eighteen others use them for parts of the file. The [source manifest](lean.sha256) pins all expanded modules. The [build order](modules.txt) lists them with `Main` last.

### Lean alone

Use a clean, case-sensitive directory with `lean` and `leanchecker` from the same Lean 4.36.0 installation on `PATH`. Run this in a fresh shell from the expanded directory:

```sh
set -eu
mkdir objects
export LEAN_PATH="$PWD/objects" LEAN_NUM_THREADS=1
cd lean
while IFS= read -r m
do
  lean -j1 -M3072 -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
  leanchecker -v "$m"
done < ../modules.txt
```

The first command in the loop checks each proof from source. The second replays that module against its imports using Lean's own kernel. Inspect the final theorem in [Main](lean/Main.lean) and the axiom reports. `BBZ.DOne.T397.source` uses no axioms. `BBZ.DOne.T397.result397`, `CSource.C_number` and `BLC.loader397` use `propext`, `Classical.choice` and `Quot.sound`.

### Automated checks

From the expanded directory you can instead use the [build script](build.py). It creates a new directory, checks the source digests, import paths and build order, runs Lean and `leanchecker`, and checks the reported axioms. It writes `report`, `axioms.tsv` and per-module logs under the new directory. Supply `--lean /path/to/bin/lean` for an installation outside Elan's default toolchain directory.

```sh
python3 -IBS build.py ../fresh
python3 -IBS verify.py
python3 -IBS verify.py --contest /path/to/bignum-results.txt
```

The last two commands are separate from the Lean proof. The [first check](verify.py) compares the bit file, the named term, the Lean list, the displayed theorem and the digests. It checks the 16 applications and reduces the driver at 0, 1 and 2. The optional contest check uses a local copy of [the results page](https://djm.cc/bignum-results.txt) from David Moews's Bignum Bakeoff. It checks the digest, expands the macros in Loader's entry and [matches all 27 parsed definitions](contest.py) to the syntax tree in `CSource.lean`.

## Sources and credits

The [earlier program](https://github.com/hzyhhzy/busy-beaver-results/blob/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208/program.lam) and [Free Return](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208) are hzyhhzy's, as are the arithmetic calculus and the method for extracting bounds from its proofs. The new accessibility proof adapts the arguments in `Values`, `Prescription` and `Access` to virtual labels. The restricted calculus adapts the extensionality and comprehension proofs to the scheduled calls. The templates identify the code taken by reference. This term uses maxilism's d1 rule with a reversed sequence of labels, a sweep that starts at the entry counter and a power at the terminal call. The C evaluation proofs and the checker adapt the 473-bit package. Ralph Loader wrote the contest program.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to original contributions only. The upstream Lean project and Loader's contest entry retain their own terms.
