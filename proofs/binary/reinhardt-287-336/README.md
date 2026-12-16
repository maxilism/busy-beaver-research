# Binary Contextual-DAG Turing Machines for Choiceless `Con(ZF(j) + Reinhardt)` (`BB(287)`) and `Con(ZF(j) + DC + Reinhardt)` (`BB(336)`)

maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

This verification packet archives two blank-tape binary Contextual-DAG Turing machines built on the 6-tag `MUL6P6` Hilbert proof enumerator (`36`-state VM core + `3`-state `BB(3)` self-booter):

1. **`nodc/reinhardt_nodc_con.tm` (`287` states):** Halts if and only if choiceless `ZF(j) + Reinhardt` (no Choice, no `DC`) is inconsistent. This matches the exact consistency strength of the 325-state `Reinhardt` machine (`-38` states).
2. **`dc/reinhardt_dc_con.tm` (`336` states):** Halts if and only if `ZF(j) + DC + Reinhardt` is inconsistent (incorporating the 64-node pure-$`\{\in\}`$ `DC_chain` axiom).

> **Metatheoretic Scope (`Con(ZF(j) + DC + Reinhardt)` vs `Con(ZFC + I_0)`):** By Bagaria, Koellner, and Woodin (2019, Theorem 2.2) and Goldberg (2020), `ZF(j) + DC + Reinhardt` proves `Con(ZFC + I_0)`, so assuming `Con(ZFC + I_0)`, `ZFC + I_0` cannot prove non-halting of `dc/reinhardt_dc_con.tm`. However, non-halting of `dc/reinhardt_dc_con.tm` holds under the strictly stronger, currently open choiceless large-cardinal hypothesis `Con(ZF(j) + DC + Reinhardt)`, not under `Con(ZFC + I_0)` alone. If `ZF(j) + DC + Reinhardt` were refuted in `ZF`, `dc/reinhardt_dc_con.tm` would halt even if `ZFC + I_0` is consistent.

## Machine Summary

| Machine | Theory | States (`boot + core + dec`) | Defined Transitions | Unique Halt | Sites | Grammar Minimization | `.tbl` SHA-256 (prefix) | `.tm` Extended-TNF SHA-256 (prefix) |
|---|---|---:|---:|---|---:|---|---|---|
| `nodc/reinhardt_nodc_con` | `ZF(j) + Reinhardt` (choiceless) | **287** (`3 + 36 + 248`) | 573 | `(44, 0)` | 6,228 | UNSAT at `Q = 286` | `4d5370f9c5a24fa9` | `ec8dd114f3ac541a` |
| `dc/reinhardt_dc_con` | `ZF(j) + DC_chain + Reinhardt` | **336** (`3 + 36 + 297`) | 671 | `(44, 0)` | 8,362 | UNSAT at `Q = 335` | `09a86269493b24dc` | `efe9e84cbfe97dae` |

Both machines start at state `0` on the blank tape, reach `100%` of states from state `0`, boot via the 3-state `BB(3)` self-booter to `pc = 12` at step `7,263` (`W = 40`) and clean `FETCH_CMD` `pc = 21` (`np = 2`, all other registers `0`) at step `71,879` (`W = 181 >> max_depth = 40`, `min_W_margin = +18`, `0` debris), and pass `100%` of pure-Python site window audits.

## Files

- `nodc/`: [PROOF.md](nodc/PROOF.md), `reinhardt_nodc_con.tm` (canonical 1-line extended-TNF), `reinhardt_nodc_con.tbl` (verbatim multi-line table), `reinhardt_nodc_meta.json`, and `verify_reinhardt.py`.
- `dc/`: [PROOF.md](dc/PROOF.md), `reinhardt_dc_con.tm` (canonical 1-line extended-TNF), `reinhardt_dc_con.tbl` (verbatim multi-line table), `reinhardt_dc_meta.json`, and `verify_reinhardt.py`.
- Shared modules at top level: `calculus_rdc_v8.py` (symbolic bytecode checker, `V_3`/`V_4` and adversarial countermodel verifier), `calculus_rdc.py` (`StackEmit` helper), `hilbert_smoke_compiler.py` (exact-`ZF171` Hilbert refutation compiler), `build_reinhardt_dc.py` (standalone DAG builder with embedded MIT-licensed `ZF171` skeleton), and `cdag_vm/` (VM runtime, window verifier, and `cdag_sim.c`).
- `SHA256SUMS`: SHA-256 digests of all files in this package.

## Verification

Run both read-only 8-suite verifiers with Python 3.10 or later and a local C99 compiler (`cc`, `gcc`, or `clang`, configurable via `CC`). All temporary C99 binaries are compiled inside auto-deleted temporary directories.

```sh
sha256sum -c SHA256SUMS
ulimit -v 2097152 && python3 -IB nodc/verify_reinhardt.py
ulimit -v 2097152 && python3 -IB dc/verify_reinhardt.py
```

Both verifiers refuse execution under `python3 -O` (`RuntimeError`, exit status `1`).

## Credits and License

- Contextual-DAG register VM architecture, `ZF171` `C_NEQ + G_B2` Hilbert calculus, and Chang's marked quotient `WFPart(Q(e))`: James Chang (`ZF192` / `ZF171`, MIT license), building on Glazer's Contextual-DAG compression paradigm.
- Original `MUL6P6` 6-tag Reinhardt and `DC_chain` encodings, 287-state and 336-state machines, proofs, and verification code: © 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
