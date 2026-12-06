# Sources, Provenance, and Licensing Boundaries

## Original Material (`© 2026 maxilism`, CC BY 4.0)

The following components of this bundle are original work by **maxilism** and are licensed under the **Creative Commons Attribution 4.0 International license (CC BY 4.0)**:

- Exposition and mathematical proofs: [`README.md`](README.md), [`PROOF.md`](PROOF.md), and this file (`SOURCES.md`).
- Lean 4 formalization: [`lean/MacroReturnKernel.lean`](lean/MacroReturnKernel.lean), [`lean/HydraMacro.lean`](lean/HydraMacro.lean), and [`lean/BB22_23_Proofs.lean`](lean/BB22_23_Proofs.lean).
- Verification scripts and toolchain metadata: [`verify.sh`](verify.sh), [`verify.py`](verify.py), and [`lean-toolchain`](lean-toolchain).
- Original machine components: the 2-state 1-bit reflection counter and spotless blank-tape boot of `M22_NAT_TNF` (`BB(22)`), and the 3-state 2-bit binary reflection counter and spotless blank-tape boot of `M23_F3_TNF` (`BB(23)`), together with their bisimilar local gadget variants and canonical `1RB`-TNF encodings.

## External Reference and Upstream Attribution

| Reference | Source & Pinned Revision | Upstream License Status | Relationship to This Bundle |
|---|---|---|---|
| **hzyhhzy `BB(20)` / `BB(21)` Forest Machines** | [`hzyhhzy/busy-beaver-results`](https://github.com/hzyhhzy/busy-beaver-results/tree/e003bff313bb43732f23c32fc07896c8fc6106b6) @ `e003bff313bb43732f23c32fc07896c8fc6106b6` (`bb20/`, `bb21/`) | **No upstream `LICENSE` file** (and no license grant in `README.md`, `README.zh-CN.md`, or `bb21/README.md`; all rights reserved by default as of commit `e003bff3` on 2026-12-06) | Originated the 8-state, 4-symbol Dyck-tree / forest Hydra macro-core architecture and 20-state binary core design (`bb20`/`bb21`), as well as the `BB(21)` baseline (`bb21/relay-21.bbchallenge.txt`) against which `M22_NAT_TNF` is compared. |

### Licensing Boundary Policy

1. **No third-party files redistributed:** No transition table files (`relay-21.bbchallenge.txt`, `root-20.bbchallenge.txt`, etc.), prose, proofs, or verification scripts from `hzyhhzy/busy-beaver-results` are copied or vendored into this bundle.
2. **Scoped CC BY 4.0 claim:** The `© 2026 maxilism` and CC BY 4.0 notices in this bundle apply **strictly** to our original prose, Lean 4 proof code, Python/shell verification code, and original reflection-counter / boot constructions. No copyright or CC BY 4.0 license claim is made over hzyhhzy's upstream forest macro-machine design or `BB(21)` baseline.
3. **Standalone mathematical audit:** The comparison with `BB(21)` in [`PROOF.md`](PROOF.md) and [`lean/HydraMacro.lean`](lean/HydraMacro.lean) (`HydraMacro.bb21_seed_to_turn2`) operates directly on the mathematical 8-state, 4-symbol macro-machine `hydraMacro` starting from the `t = 681` Dyck word `111010010010 . ##` ($\omega^{\omega^2+1}+1$). Readers wishing to replay `relay-21.bbchallenge.txt` directly should obtain it from the pinned upstream repository above under its own terms.
