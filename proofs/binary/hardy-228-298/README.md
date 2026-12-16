# Sub-300 Ordinal Notation Milestones: `SRPD-228`, `RPD-272`, and `ARD2-298`

maxilism · CC BY 4.0 ([LICENSE](LICENSE))

Self-contained verification packet for three sub-300 binary Turing machines (`BB(228)`, `BB(272)`, `BB(298)`) and three closed pure Binary Lambda Calculus (BLC) terms (`653`, `947`, and `1,183` bits) implementing Hardy diagonalizations of `SRPD`, `RPD`, and skyline `ARD2` from [`hzyhhzy/column-ordinal-notations-hzy`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/b146bf1fd9fe8d539f458310723c3d1f81a4443f) at pinned commit `b146bf1fd9fe8d539f458310723c3d1f81a4443f` (`2026-12-07T17:18:33Z`).

## Summary Table

| Machine / Term | Ordinal System and Strength | Binary TM States (`writer + eval`) | Static Reachability | Unique Halt (`0LZ`) | Compact BLC (`.blc`) | `HANDOFF_D0` Step (`bits`, `0` err) | `.blc` / `table.tm` SHA-256 (prefix) | Proof and Verifier |
|---|---|---:|---:|---|---:|---|---|---|
| **`SRPD-228`** | `SRPD` (`> lim(TBMS)`, paper transfer from `RPD(1,2)`) | **228** (`177 + 51`) | `228/228` | `(211, 0)` | **653**b (`3,124`b TM src) | `11,750,576,805` (`153,244`b) | `5e2855cc` / `a40ab22a` | [PROOF.md](srpd-228/PROOF.md) · [`verify_srpd.py`](srpd-228/verify_srpd.py) |
| **`RPD-272`** | `RPD` (`>= 1-Y`, Lean-4 proved well-ordered) | **272** (`221 + 51`) | `272/272` | `(255, 0)` | **947**b (`4,423`b TM src) | `23,155,810,010` (`215,140`b) | `5c3d0cfb` / `9faf0147` | [PROOF.md](rpd-272/PROOF.md) · [`verify_rpd.py`](rpd-272/verify_rpd.py) |
| **`ARD2-298`** | Skyline `ARD2` (`> ARD > RPD >= 1-Y`, Lean-4 proved well-ordered) | **298** (`247 + 51`) | `298/298` | `(281, 0)` | **1,183**b (`3,936`b TM src) | `17,973,647,177` (`189,520`b) | `77445629` / `35b66c91` | [PROOF.md](ard2-298/PROOF.md) · [`verify_ard2.py`](ard2-298/verify_ard2.py) |

All three machines start at state `0` on blank tape $`0^\infty`$ (`1RB`-start `rows[0][0] == [1, "R", 1]`), reach `100%` of states statically from state `0`, have `0` static evaluator-to-writer escape edges, embed the identical 51-state `Delta_2_EFB v8 c3` evaluator (`eval_sha256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`, verified across `70/70` local windows and `74/74` rules), and pass literal 1-step C99 blank-tape handoff and exact Block-12 post-handoff verification with `0` mismatches, `0` debris, and `0` escapes.

## Three-Layer Audit Walkthrough

1. **Layer 1: Ordinal Notation Semantics and Well-Ordering Scope.**
   - **`SRPD-228`:** Encodes `SRPD` as a 1-indexed parent matrix $`G(j, r)`$ with boundary invariant $`G(j, 0) = j`$, eliminating the empty-column branch. Well-ordering transfers by `hzyhhzy`'s paper correspondence (`notations/SRPD/correspondence.md`, $`\lvert \mathrm{SRPD} \rvert = \lvert \mathrm{RPD}(1,2) \rvert = \lvert \mathrm{e0MN}(1,3) \rvert`$) from `RPD`'s Lean-4 well-ordering theorem, and `research/srpd-tbms/README.md` gives the paper bound $`\mathrm{TBMS\ Limit} \le \mathrm{SRPD}(1,2,4,8,4,1,2,9,38,4,12,42,44) < \mathrm{SRPD}(1,2,4,8,4,2) < S[5]`$ (not a separate Lean theorem).
   - **`RPD-272`:** Encodes standard `RPD` diagrams under the `P1` max-parent quotient $`G(k, r, j)`$, proved to be an exact bisimulation of `(fs, is_zero)` on all layer-contiguous / standard `RPD` diagrams (where `scan` finds exact maximum active layer $`K`$ and dominated smaller-parent edges cannot affect controller selection, seam trimming, or shifts). Well-ordering on `Standard` with `TOP` is machine-checked in host Lean `4.33.1` (`OrdinalFormal.RPDFiniteDemand.standard_with_top_strictWellOrder`, 36-module closure, axioms $`\subseteq \{\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}\}`$). The paper comparison $`\alpha_{\text{1-Y}} \le \alpha_{\mathrm{RPD}}`$ lives in `notations/RPD/y-lower-bound/` and the upstream README comparison chain.
   - **`ARD2-298`:** Encodes legal skyline `ARD2` diagrams via an exact bijection to the lexicographically downward-closed matrix $`G(j, k, r)`$, reducing both `SELF` rebindings and the seam borrow-ceiling `predecessor` to branchless Church arithmetic. Well-ordering on `Standard` with `TOP` is machine-checked in host Lean `4.33.1` (`OrdinalFormal.ARD2Skyline.standard_with_top_strictWellOrder`, 57-module closure, axioms $`\subseteq \{\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}\}`$). The driver computes $`f(f(2)) = H'_{\mathrm{ARD2}}(\mathrm{TOP}[M], M + 1)`$ with $`M = H'_{\mathrm{ARD2}}(A_2, 3) \gg 10^{1000}`$, diagonalizing `ARD2`, whose order type satisfies $`\alpha_{\mathrm{ARD2}} > \lvert \mathrm{ARD2}(1,3) \rvert \ge \alpha_{\mathrm{ARD}} > \alpha_{\mathrm{RPD}} \ge \alpha_{\text{1-Y}}`$ per `proofs/paper/ard-le-ard2-13.md` and `proofs/paper/rpd-le-ard-a2.md` (upstream paper embeddings do not assert indexed fundamental-sequence commutation across distinct systems).
2. **Layer 2: Pure-$`\beta`$ Equivalence (`eta = False`) and `0`-$`\beta`$ Pinned-AIT Compilation.**
   - Every compact `.blc` file (`srpd.blc`, `rpd.blc`, `ard2.blc`, zero trailing newline) compiles bit-for-bit (`0` hidden $`\beta`$-steps) from its pinned single-binder `.lam` listing.
   - Holding $`U = \lambda x.\ x\,x`$ opaque and enforcing strict `eta = False` (verified via negative non-equivalence controls), every verifier proves `<slug>.textbook.lam` $`=_\beta`$ `<slug>.blc` $`=_\beta`$ `tm_source.blc`.
3. **Layer 3: `DAG-DFS v5` + `OPS_HYBRID1` + `Delta_2_EFB v8 c3` Compilation and Blank-Tape Execution.**
   - Each `tm_source.blc` compiles via `OPS_HYBRID1` to a verified balanced $`\Delta_2`$ prefix tree, checked for `0` unsafe arities under `strict_run_d2` on `C_0..C_3` and live engine inputs, then compressed via `DAG-DFS v5` SLP (`best.slp`) into a binary writer feeding the 51-state `Delta_2_EFB v8 c3` evaluator.
   - Each verifier checks `table.tm` (1-line canonical extended TNF) == `table.tbl` (flat C99 table) == `table.json`, `100%` static reachability (`228/228`, `272/272`, `298/298`), unique halt `(eval_offset + 34, 0) = 0LZ`, and `0` static escapes.
   - Five companion blank-tape-to-HALT smoke TMs ([`smoke-halt/`](smoke-halt/), `BB(114)` to `BB(136)`) compiled through the exact same pipeline boot from $`0^\infty`$ and halt cleanly at `Z` (`11.66M` to `14.07B` steps, `0` escapes).

## Package Layout

- [`srpd-228/`](srpd-228/): `PROOF.md`, `srpd.blc`, `srpd.lam`, `srpd.textbook.lam`, `tm_source.blc`, `table.tm`, `table.tbl`, `table.json`, `best.slp`, `receiver.json`, `want_2bit.txt`, `sim_c99_literal.txt`, `sim_block12.txt`, and `verify_srpd.py`.
- [`rpd-272/`](rpd-272/): `PROOF.md`, `rpd.blc`, `rpd.lam`, `rpd.textbook.lam`, `tm_source.blc`, `table.tm`, `table.tbl`, `table.json`, `best.slp`, `receiver.json`, `want_2bit.txt`, `sim_c99_literal.txt`, `sim_block12.txt`, and `verify_rpd.py`.
- [`ard2-298/`](ard2-298/): `PROOF.md`, `ard2.blc`, `ard2.lam`, `ard2.textbook.lam`, `tm_source.blc`, `table.tm`, `table.tbl`, `table.json`, `best.slp`, `receiver.json`, `want_2bit.txt`, `sim_c99_literal.txt`, `sim_block12.txt`, and `verify_ard2.py`.
- [`smoke-halt/`](smoke-halt/): `README.md`, `sim_halt_block12.c`, and five blank-tape-to-HALT smoke TMs (`SMOKE_C0`, `SMOKE_C1`, `SMOKE_C2`, `SMOKE_HARDY_C0`, `SMOKE_HARDY0`).
- [`ref/`](ref/): `README.md` and verbatim pinned upstream kernels `srpd.py`, `rpd.py`, and `ard2.py` (`b146bf1fd9fe8d539f458310723c3d1f81a4443f`, excluded from CC BY 4.0).
- `sim_full_c99.c` and `sim_block16_c99.c`: Shared standalone C99 blank-tape simulators.
- `SHA256SUMS`: Cryptographic SHA-256 digests of every file in this package.

## Quick Verification

Requires Python 3.10+ (standard library only). All three verifiers refuse execution under `python3 -O` (`RuntimeError`, exit status `1`).

```sh
sha256sum -c SHA256SUMS
ulimit -v 2097152 && python3 -IB srpd-228/verify_srpd.py
ulimit -v 2097152 && python3 -IB rpd-272/verify_rpd.py
ulimit -v 2097152 && python3 -IB ard2-298/verify_ard2.py
```

Optional literal 1-step C99 blank-tape handoff verification:

```sh
gcc -O3 -march=native -o sim_full_c99 sim_full_c99.c
./sim_full_c99 srpd-228/table.tbl srpd-228/want_2bit.txt 177 10
./sim_full_c99 rpd-272/table.tbl rpd-272/want_2bit.txt 221 3
./sim_full_c99 ard2-298/table.tbl ard2-298/want_2bit.txt 247 3
```

## Credits and License

- Upstream notation definitions, Python kernels, Lean 4 formalizations, and comparison papers: `hzyhhzy` ([`column-ordinal-notations-hzy`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/b146bf1fd9fe8d539f458310723c3d1f81a4443f) at `b146bf1fd9fe8d539f458310723c3d1f81a4443f`), building on `@Phyrion` (1-Y well-ordering proof), `@test_alpha0` (reduction to $`\mathrm{KP}_\omega + \exists\text{ uncountable ordinal}`$ and inventor of `e0MN`), and `GPT6-astra` (deviser of `RPD`, `ARD`, and `ARD2`).
- Binary Lambda Calculus wire format and pinned single-binder grammar: John Tromp.
- Shared 51-state `Delta_2_EFB v8` evaluator adapts eight instructions of `hzyhhzy`'s `BB20` parser (`d1ef5dd0e17511c39a0509f4379deb69af901632`).
- Original functional-matrix BLC terms, `DAG-DFS v5` binary TMs, proofs, and verification code: (c) 2026 maxilism, [CC BY 4.0](LICENSE) (see [LICENSE](LICENSE) for third-party exclusions).
