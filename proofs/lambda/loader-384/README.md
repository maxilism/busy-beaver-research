# A 384-bit lambda term above Loader's number

maxilism

**BBλ(384) > Loader's number.** This [closed term](loader-384.lam) has a unique reachable β-normal form, the Church numeral for an integer $d$ greater than Loader's number. Its normal form has $5d+6$ bits in John Tromp's binary lambda calculus.

[Raw bits](loader-384.blc) · [Lean theorem](lean/Main384.lean) · [Proof outline](PROOF.md)

The term saves 13 bits over the [397-bit construction](https://github.com/maxilism/busy-beaver-research/tree/83f8da4d5636633e610002382175df51005f9bb9/proofs/lambda/loader-397). Each new row computes its label by running the function it already holds on an empty table. This removes a separate calculation from the driver.

## Verification

Keep the [397-bit package](../loader-397/) beside this directory. The offline check needs Python 3.10 or later. It compares the listing, bits and [Lean literal](lean/ColdReader.lean.in), checks the proof inputs and tests the driver on 0, 1 and 2.

```sh
sh verify.sh
```

To check the full proof, install Lean 4.36.0 with Elan and choose two new directories. The first command downloads 19 pinned source files and checks their hashes. The second runs offline.

```sh
sh verify.sh --github --restore ../expanded
python3 -IBS ../expanded/build.py ../build
```

For an offline build, replace `--github` with `--upstream /path/to/busy-beaver-results` at [this revision](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319). To compare all 27 C definitions with the [contest text](https://djm.cc/bignum-results.txt), run `sh verify.sh --contest /path/to/bignum-results.txt`.

The [build script](build.py) checks all 252 modules against the [source hashes](lean.sha256), compiles them with warnings as errors and replays each with Lean's `leanchecker`. It records the axiom reports in `axioms.tsv`. The theorem `BLC.loader384` uses `propext`, `Classical.choice` and `Quot.sound`.

## Credits

[Free Return](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208), the arithmetic calculus and proof extraction are by hzyhhzy. The term uses maxilism's d1 rule. The proof reuses 220 Lean modules from the 397-bit package. The scripts adapt its verification tools. Ralph Loader wrote the contest entry.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to original contributions only. The upstream sources and contest entry retain their own terms.
