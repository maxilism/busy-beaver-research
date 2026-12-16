# 358-State Binary Contextual-DAG ZFC Diagonalizer

maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

This package contains a self-contained **358-state, 2-symbol** blank-tape Turing machine (`zfc_diag.tm` / `zfc_diag.tbl`) implementing a $`V_{2h}`$ rank-reflection `ZFC` diagonalizer with a non-vacuous true-tetration super-clock, together with two matching small-clock smoke twins (`B = 1` and `B = 2`, 351 states each), full mathematical proof (`PROOF.md`), standalone builder/VM library, SAT minimality bundle, and an offline 7-suite symbolic and C99 verifier.

## Key Facts

- **Flagship Machine (`zfc_diag.tm`, `zfc_diag.tbl`):**
  - **358 states**, 2 symbols (`3` `BB(3)` self-booter + `46` Contextual-DAG VM core + `309` decoder states, `358/358` reachable from state `0`, `-164` states vs `BB(522)`).
  - `715` defined transitions and strictly `1` unique global HALT transition at `(349, 0)` (canonical `---` in `.tbl` and `1RZ` in 1-line extended TNF `.tm`).
  - Boots from an all-zero blank tape to canonical `(root = 49, pc = 0, W = 28, regs = [0]*14)` in `4,547` TM steps with zero tape debris, reaching safe window width `W = 75 > max_depth = 74` at step `16,843` (`min_W_margin = +10`).
  - **True-Tetration Super-Clock:** $`B' = h^{f^{44}(0)}(0) > 2 \uparrow\uparrow (2 \cdot f^{44}(0) + 2) > 2 \uparrow\uparrow (2^{2^{44}}) \gg 2 \uparrow\uparrow (2^{65536})`$, where $`f(t) = \mathrm{cI}(0, t) = 2t^2 + 2t + 4`$ and $`h(t) = f^{f(t)}(0)`$.
  - **Anti-Vacuity Certificate:** A raw-kernel-verified `C_NEQ + G_B2` Hilbert derivation of $`\Theta_{\mathrm{HF}}(\bot)`$ (`code = 0`, witness $`v_0 = \emptyset \in V_1`$, conservative worst-case compiled list length $`L^*_{\mathrm{wc}} = 3{,}456{,}146{,}931 < 2^{32}`$) yields an explicit matching index $`k^* < 2^{2^{2^{32}}} < 2 \uparrow\uparrow 7 \ll 2 \uparrow\uparrow (2^{2^{44}}) < B'`$ (with matching rank witness $`\Theta_{V_2}(\bot)`$ having $`L^*_{\mathrm{wc}} = 3{,}114{,}311{,}760 < 2^{32}`$ and $`m^* < 2^{2^{2^{32}}} < 2 \uparrow\uparrow 7 \ll B'`$), guaranteeing that `zfc_diag.tm` verifies genuine `ZFC` proofs and enters `search_vh` on blank tape.
  - **Conditional Halting & Dominance:** Halts cleanly from blank tape under arithmetic `1-Con(ZFC)` (leaving $`R_N = D^{B'}(0)`$ and all other 13 registers equal to `0`), where $`D`$ eventually dominates every `ZFC`-provably-total unary computable function (`PROOF.md`, Theorems 1 to 3).
  - **SAT Minimality:** Proved UNSAT at `357` states under Shortcut + Gauge + Dead CDCL SAT and History-Split + `1,042` lifted rejoin-edit CEGAR SAT.
- **Matching Small-Clock Smoke Twins (`B = 1`, `B = 2`):**
  - `zfc_diag_smoke_b1.{tbl,tm}` (`351` states, unique HALT `(341, 0)` / `1RZ`, UNSAT at `350`): halts from blank tape in `83,715` TM steps with $`R_N = D^1(0) = 1`$, all other 13 registers `0`, `W_final = 201`, `0` debris.
  - `zfc_diag_smoke_b2.{tbl,tm}` (`351` states, unique HALT `(342, 0)` / `1RZ`, UNSAT at `350`): halts from blank tape in `150,837` TM steps with $`R_N = D^2(0) = 2`$, all other 13 registers `0`, `W_final = 254`, `0` debris.

## Files

| File | Description |
|---|---|
| `zfc_diag.tm`, `zfc_diag.tbl` | Flagship 358-state binary Turing machine (extended TNF 1-line format and 1-line-per-state table) |
| `zfc_diag_smoke_b1.{tm,tbl}` | 351-state small-clock twin (`B = 1`, halts from blank tape in `83,715` steps) |
| `zfc_diag_smoke_b2.{tm,tbl}` | 351-state small-clock twin (`B = 2`, halts from blank tape in `150,837` steps) |
| `PROOF.md` | Complete specification, true-tetration clock bound, anti-vacuity certificate, and Theorems 1 to 3 |
| `verify_zfc_diag.py` | Offline 7-suite structural, symbolic AST, concrete RM, C99 lockstep, and SAT-bundle verifier |
| `reference_zfc_diag.py` | Clean mathematical reference implementation (`C_NEQ + G_B2`, `gen_delta0`, finite-model checks) |
| `build_zfc_diag.py` | Standalone Contextual-DAG builder (with embedded MIT-licensed `zf_173` node table) |
| `cdag_vm/` | Standalone Contextual-DAG IR, compiler, VM core, verifier, and C99 simulator (`cdag_sim.c`) |
| `zfc_diag_meta.json` | Machine metadata, register permutation, warm-up telemetry, and SHA-256 digests |
| `zfc_diag_v2_sat_bundle.json` | Exact SAT minimization bundle for the 358-state flagship binary |
| `SHA256SUMS` | SHA-256 integrity manifest for all release files |

## Verification

Requires Python 3 and a C99 compiler (`gcc` or `cc`):

```bash
sha256sum -c SHA256SUMS
ulimit -v 2097152 && python3 -IB verify_zfc_diag.py    # Expected: EXIT 0 (all 7 suites PASS)
ulimit -v 2097152 && python3 -OIB verify_zfc_diag.py   # Expected: EXIT 1 (refuses -O)
```

## SHA-256 Digests (Compiled Binaries)

```text
72ae2927cc64b34940d175705044a2a3f6308a6d2d4521f583c5307f29039eaa  zfc_diag.tbl
29eb6c3c2b6a54dd237ac98bfe16cf230e0378f283c3d2d8c9101540d18218da  zfc_diag.tm
308dbe8b18d587dcc0ad6d10b4b9e37a47c9836013c75f48e39fd5507810cf4a  zfc_diag_smoke_b1.tbl
b0a85cfab6ed6add541a3881da3f453f99fae23ee0f907d73460c64a4e2795a2  zfc_diag_smoke_b1.tm
b7785259e23ed352fae6b74b7c814034c355eec0ea26aef11ea04cb3d953a459  zfc_diag_smoke_b2.tbl
5a4762573f19a3e9e5b37d133792131dd332ad54f2a525ac1480bad40ce22d30  zfc_diag_smoke_b2.tm
```

## Attribution and License

- The embedded 178-node proof-checker DAG skeleton (`_ZF173_NODES` in `build_zfc_diag.py`) and the `C_NEQ + G_B2` Hilbert calculus coding derive from the MIT-licensed `ZF171` / `zf_173` Lean 4 formalization (`TreeData.lean`, `Calculus.lean`, `StandardSoundness.lean`, `FoundationGate.lean`, `GateModel/Hull.lean`, `CGB2Core.lean`).
- Original 358-state ZFC diagonalizer, true-tetration super-clock, proofs, and verification code: © 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
