# Sources, Provenance, and Licensing Boundaries

## Original Material (`© 2026 maxilism`, CC BY 4.0)

The following components of this bundle are original work by **maxilism** and are licensed under the **Creative Commons Attribution 4.0 International license (CC BY 4.0)**:

- Exposition and mathematical proofs: [`README.md`](README.md), [`PROOF.md`](PROOF.md) (including the pointwise Veblen FGH monotonicity proof on $\mathbb{N}_{\ge 1}$, the $K \ge 1500$ Reflected-Pass Amplification Lemma, and the $d = 5$ extension for $K \ge 2400$), and this file (`SOURCES.md`).
- Lean 4 formalization: [`lean/MacroReturnKernel.lean`](lean/MacroReturnKernel.lean), [`lean/LPrSSMacro.lean`](lean/LPrSSMacro.lean), and [`lean/BB25_32_Proofs.lean`](lean/BB25_32_Proofs.lean) (`124` theorems total, `87` explicitly `#print axioms`-audited).
- Clean-room verification scripts and toolchain metadata: [`verify.sh`](verify.sh), [`verify.py`](verify.py), and [`lean-toolchain`](lean-toolchain).
- Original machine constructions: the $d$-independent `J = 9` self-reflection portal discovery, the `+1`-state 1-bit reflection counter and `91`-step blank-tape boot of Family 1 (`19 + 3d`: `LPRSS25_F2`, `LPRSS28_F2`, `LPRSS31_F2`), and the `+2`-state 2-bit binary reflection counter and `53`-step blank-tape boot of Family 2 (`20 + 3d`: `LPRSS26_F4`, `LPRSS29_F4`, `LPRSS32_F4`), together with their canonical `1RB`-TNF encodings.

## External References and Upstream Attribution

| Reference | Source & Pinned Revision | Upstream License Status | Relationship to This Bundle |
|---|---|---|---|
| **hzyhhzy `BB(24)` / `BB(27)` / `BB(30)` LPrSS Machines** | [`hzyhhzy/busy-beaver-results`](https://github.com/hzyhhzy/busy-beaver-results/tree/e003bff313bb43732f23c32fc07896c8fc6106b6) @ `e003bff313bb43732f23c32fc07896c8fc6106b6` (`bb24-27-30/`) | **No upstream `LICENSE` file** (no `LICENSE`, `COPYING`, `NOTICE`, or license grant in any file as of commit `e003bff3` on 2026-12-06; all rights reserved by default) | Originated the `18 + 3d` binary LPrSS macro-core (`local(d)`), bounded-width 2-bit encoding, and Sections 1–6 termination, 4-Vertex Lemma, and Veblen FGH simulation framework (`BB(24) > F_{\zeta_0}(5)`, `BB(27) > F_{\varphi_3(0)}(5)`, `BB(30) > F_{\varphi_4(0)}(5)`). |
| **hzyhhzy `I3`-Conditional `BB(25)` / `BB(26)` Laver Machines** | [`hzyhhzy/laver-table-atlas`](https://github.com/hzyhhzy/laver-table-atlas/tree/788199b7fa10a0eb4187da18b473613eb6fa42fe) @ `788199b7fa10a0eb4187da18b473613eb6fa42fe` (`busy-beaver/row6-25x2/`, `busy-beaver/row17-26x2/`) | Referenced for scholarly comparison only | Establishes `I3`-conditional bounds $\mathrm{BB}(25) > q(6, 3)$ and $\mathrm{BB}(26) > q(17, 5)$ under the rank-into-rank large-cardinal axiom `I3`; contrasted in [`README.md`](README.md) with our unconditional bounds at `25` and `26` states. |

### Licensing Boundary Policy

1. **Zero third-party files redistributed:** No files, Python scripts (`machine.py`, `verify.py`), transition table files (`lprss-24.tm`, `lprss-27.tm`, `lprss-30.tm`, `lprss-24.bbchallenge.txt`), or prose (`README.md`, `README.zh-CN.md`) from `hzyhhzy/busy-beaver-results` are copied, vendored, or redistributed anywhere in this bundle.
2. **Clean-room verifier and formalization:** Both `lean/*.lean` and `verify.py` are written completely from scratch and operate directly on the six self-contained canonical `1RB`-TNF tables in [`tables/`](tables/) without importing or embedding upstream scripts or table generators.
3. **Scoped CC BY 4.0 claim:** The `© 2026 maxilism` and CC BY 4.0 notices in this bundle apply **strictly** to our original prose, Lean 4 formalization, Python/shell verification scripts, and original reflection-portal / counter / boot / mathematical proof contributions. No copyright or CC BY 4.0 license claim is made over hzyhhzy's upstream `18 + 3d` LPrSS core design or proof text. Readers wishing to inspect the upstream `bb24-27-30` proof or replay `lprss-{24,27,30}` directly should obtain them from the pinned upstream repository above under its own terms.
