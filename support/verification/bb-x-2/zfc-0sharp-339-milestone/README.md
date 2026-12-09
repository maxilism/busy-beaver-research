# Binary Contextual-DAG Turing Machine Independent of `ZFC + 0#` (`BB(339)`)

maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

**339 working states, two symbols, one unique global halt.** This verification packet archives a blank-tape binary Contextual-DAG Turing machine (`zfc_0sharp.tm`, verbatim multi-line table `zfc_0sharp.tbl`) whose halting problem is provably equivalent in Peano Arithmetic to the inconsistency of `ZFC + 0#`:

```math
\mathrm{PA} \;\vdash\; \mathrm{Con}(\mathrm{ZFC} + 0^\#) \;\longleftrightarrow\; \mathrm{Con}(T_{0^\#}) \;\longleftrightarrow\; \mathrm{Con}(C_{0^\#}) \;\longleftrightarrow\; \mathrm{NonHalting}(M_{0^\#}).
```

Complete soundness (via Silver's indiscernibles and a primitive-recursive syntactic translation $`\mathrm{Tr}(c)`$), choice-free completeness (via Kunen's Theorem inside $`L[U]`$), and enumerator completeness (`cWordPA` / `cWordLA`) proofs are given in [PROOF.md](PROOF.md).

## Machine Summary

| Metric | Value |
|---|---|
| **Theory** | `ZFC + 0#` (strictly stronger than `ZFC + Weakly Compact`) |
| **Total States** | **339** (`3` `BB(3)` self-booter + `36` VM core + `300` decoder) |
| **Defined Transitions / Halt** | `677` defined, strictly `1` unique global halt `(44, 0)` |
| **Reachability / Sites / Depth** | `339/339` reachable from state `0`, `9,004/9,004` sites verified, `max_depth = 63` |
| **Blank-Tape `BB(3)` Boot** | `pc = 12` at step `7,263` (`W = 40`), clean `FETCH_CMD` `pc = 21` (`np = 2`, all other regs `0`) at step `71,839` (`W = 181 >> 63`, `min_W_margin = +18`, `0` debris) |
| **Verbatim `.tbl` SHA-256** | `2391cc8e4a500c4c4299921180f02805c455c75aba3a9402446cff0d15ef5c4b` |
| **Canonical `.tm` SHA-256** | `dfdd17e42a0f9cf86d70b7529faa406132577fc056ecaf6a7d2cadeb59423626` |

## Files

- `zfc_0sharp.tm` and `zfc_0sharp.tbl`: 339-state binary machine in canonical 1-line extended-TNF (`1RZ` at `(44, 0)`) and multi-line whitespace-delimited (`---` at `(44, 0)`) formats, verified transition-for-transition identical.
- `zfc_0sharp_meta.json`: structural parameters, axiom permutation, core state map, boot milestones, and SHA-256 pins.
- `PROOF.md`: complete two-sided equiconsistency and independence proof in Peano Arithmetic.
- `calc_0sharp.py`: exact 8-tag Hilbert calculus $`C_{0^\#}`$ and step enumerator reference.
- `build_0sharp.py`: standalone Contextual-DAG compiler and symbolic RPN equivalence checker.
- `cdag_vm/`: standalone Contextual-DAG VM runtime, window verifier, and C99 lockstep simulator source (`cdag_sim.c`).
- `verify_0sharp.py`: standalone read-only `-O`-hardened 6-suite offline verifier (Python 3.10+ stdlib and a C99 compiler).
- `SHA256SUMS`: SHA-256 digests of all files in this directory.

## Verification

Run the read-only verifier from this directory with Python 3.10 or later and a local C99 compiler (`cc`, `gcc`, or `clang`, configurable via `CC`). All temporary C99 binaries are compiled inside auto-deleted temporary directories.

```sh
sha256sum -c SHA256SUMS
ulimit -v 2097152 && python3 -IB verify_0sharp.py
```

The verifier refuses execution under `python3 -O` (`RuntimeError`, exit status `1`).

## Credits and License

- Contextual-DAG register VM architecture and `C_NEQ + G_B2` Hilbert proof-word design: James Chang (`ZF192` / `ZF171`, MIT license) and Google LLC (`zf_173`, MIT license), building on Glazer's Contextual-DAG compression paradigm.
- Original 8-tag `T_{0#}` calculus, `MoveRank` / `EExportSepM` formalization, 339-state machine, proofs, and verification code: © 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
