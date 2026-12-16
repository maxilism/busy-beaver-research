# Busy Beaver Lower Bounds for `BB(22)` and `BB(23)`

**maxilism**

Concrete, blank-tape, canonical `1RB`-TNF binary Turing machines establishing new lower bounds for `BB(22)` and `BB(23)`, backed by a self-contained Lean 4.36.0 kernel verification suite (`50` audited theorems, zero `sorry`, zero `native_decide`, standard axioms only) and a zero-dependency Python 3 verifier.

---

## Main Results

Let $\Sigma(n)$ and $S(n) = \mathrm{BB}(n)$ denote the maximum number of ones left on the tape and maximum number of steps taken, respectively, by a halting $n$-state, $2$-symbol Turing machine started from state `A` on an all-zero two-way infinite tape. Let $f_\alpha$ denote the standard Wainer fast-growing hierarchy ($f_0(n) = n + 1$, $f_{\alpha+1}(n) = f_\alpha^n(n)$, $f_\lambda(n) = f_{\lambda[n]}(n)$).

| States | Machine (`1RB`-TNF) | Blank-Tape Boot (`A@0`) | Reflection Counter | Hardy Ordinal | Verified Lower Bound ($\Sigma$ and $\mathrm{BB}$) |
|---:|---|---|---|---|---|
| **22** | **[`M22_NAT_TNF`](tables/m22_nat_tnf.bbchallenge.txt)** | `t = 142`: spotless `[E:.] 11110000` (`h = -6`, `min_mark = -5`, 0 left marks) | 2-state 1-bit (`00 -> 01 -> Z`) | $\varepsilon_0 + \omega^{\omega^\omega}$ | **$\mathrm{BB}(22) \ge \Sigma(22) > f_{\varepsilon_0}\!\bigl(f_{\omega^3}(f_{\omega^2+\omega+1}(2))\bigr) \gg S(\mathrm{BB}(21))$** |
| **23** | **[`M23_F3_TNF`](tables/m23_f3_tnf.bbchallenge.txt)** | `t = 196`: spotless `[E:.] 1111100000` (`h = -2`, `min_mark = -1`, 0 left marks) | 3-state 2-bit (`00 -> 01 -> 10 -> 11 -> Z`) | $\varepsilon_0 \cdot 3 + \omega^{\omega^{\omega^\omega}}$ | **$\mathrm{BB}(23) \ge \Sigma(23) > f_{\varepsilon_0}^3\!\bigl(f_{\omega^{\omega^3+1}}(2)\bigr)$** |

- **Theorem 1 (`BB(22)`):** `M22_NAT_TNF` halts from blank tape with $\Sigma(\mathrm{M22\_NAT\_TNF}) > f_{\varepsilon_0}\!\bigl(f_{\omega^3}(f_{\omega^2+\omega+1}(2))\bigr)$, strictly beating not only the productivity $\Sigma(\mathrm{BB}(21))$ but also the halting time $S(\mathrm{BB}(21))$ of hzyhhzy's 21-state binary forest machine (`relay-21`).
- **Theorem 2 (`BB(23)`):** `M23_F3_TNF` adds one state to upgrade the 1-bit latch into a 2-bit binary reflection counter, executing three nested $f_{\varepsilon_0}$ Hydra passes before halting unconditionally with $\Sigma(\mathrm{M23\_F3\_TNF}) > f_{\varepsilon_0}^3\!\bigl(f_{\omega^{\omega^3+1}}(2)\bigr)$.

Full proofs, ordinal calibrations, and the theorem-by-theorem mapping to Lean 4 are given in [`PROOF.md`](PROOF.md).

---

## Canonical `1RB`-TNF Transition Tables

Both tables start in state `A` on an all-zero tape, visit every state in strictly increasing first-occurrence order (`A..V` by `t = 50` for `M22_NAT_TNF`; `A..W` by `t = 58` for `M23_F3_TNF`), and have a single explicit writing halt transition (`L0 = 1RZ` and `R0 = 1RZ`, respectively).

### `M22_NAT_TNF` (22 states) — [`tables/m22_nat_tnf.bbchallenge.txt`](tables/m22_nat_tnf.bbchallenge.txt)

```text
1RB0RB_1LC1RA_0RN1RD_0LF0LE_0LP1LD_1LG0LG_1LH1LF_1RI1LP_1LQ1RJ_0RO1RK_0LL0RA_1RZ0LM_1RN0LL_0RJ1LR_0RP0RS_1LQ0LH_0RK1RO_1LN0LN_1RT0RT_1LU1RS_0LG1RV_0LA1RU
```

### `M23_F3_TNF` (23 states) — [`tables/m23_f3_tnf.bbchallenge.txt`](tables/m23_f3_tnf.bbchallenge.txt)

```text
1RB0LR_0RC1RK_0RD1LS_0RE1RH_0RF0RT_1LG0LO_0RH1RE_0LQ0RI_1RJ0RJ_1LB1RI_0LM0LL_0LF1LK_1LN0LN_1LO1LM_1RP1LF_1LG1RD_1RC0LA_1RZ0LQ_1LC0LC_1RU0RU_1LV1RT_0LN1RW_0LI1RV
```

---

## Reproducing Verification

### Full Lean 4.36.0 + Python Verification (Cold Start)

With **Lean 4.36.0** (matching [`lean-toolchain`](lean-toolchain)) and **Python 3.10+** on `PATH`, run from this directory:

```sh
./verify.sh
```

(Or set `LEAN=/path/to/lean ./verify.sh`, or run `python3 -B verify.py --with-lean`.)

`verify.sh` compiles all three Lean modules (`MacroReturnKernel.lean`, `HydraMacro.lean`, `BB22_23_Proofs.lean`) from cold start with `-DwarningAsError=true` inside a fresh temporary directory that is deleted automatically on exit (leaving zero `.olean` build artifacts in the working tree), audits all `50` `#print axioms` lines to enforce standard Lean axioms only (`{propext, Classical.choice, Quot.sound}`), checks Lean source hygiene (zero `sorry`, zero `axiom`, zero `native_decide`), checks exact table-to-Lean transition equality, and runs the independent Python test suite (`~8s` total).

### Fast Pure-Python Check Only

```sh
python3 -B verify.py
```

Runs in `< 0.2s` using only the Python standard library.

---

## Directory Layout

| Path | Description |
|---|---|
| [`README.md`](README.md) | Overview, main theorems, canonical tables, and replay instructions |
| [`PROOF.md`](PROOF.md) | Complete mathematical proof, dominance over `BB(21)`, and claim-to-Lean map |
| [`SOURCES.md`](SOURCES.md) | Provenance, upstream attribution (`hzyhhzy`), and license boundaries |
| [`lean-toolchain`](lean-toolchain) | Pinned Lean toolchain (`leanprover/lean4:v4.36.0`) |
| [`verify.sh`](verify.sh) | Portable cold-start Lean 4.36.0 + Python verifier (temp build dir, no `.olean` residue) |
| [`verify.py`](verify.py) | Standalone zero-dependency Python 3.10+ verifier & `#print axioms` auditor |
| [`tables/`](tables/) | Canonical `1RB`-TNF BBChallenge strings (`m22_nat_tnf.bbchallenge.txt`, `m23_f3_tnf.bbchallenge.txt`) |
| [`lean/MacroReturnKernel.lean`](lean/MacroReturnKernel.lean) | Framed Turing machine path kernel (`Path`, `frame`, `framed`, `haltLift`, `pushR`/`pushL`) |
| [`lean/HydraMacro.lean`](lean/HydraMacro.lean) | 8-state 4-symbol `hydraMacro` formalization, 2-bit bisimulation lifting, inductive laws & seed traces |
| [`lean/BB22_23_Proofs.lean`](lean/BB22_23_Proofs.lean) | Direct Lean 4 proofs on `M22_NAT_TNF` and `M23_F3_TNF` + 50 `#print axioms` audits |

---

## Attribution and License

- **Original material (`© 2026 maxilism`):** The original exposition (`README.md`, `PROOF.md`, `SOURCES.md`), Lean 4 formalization (`lean/*.lean`), verification scripts (`verify.sh`, `verify.py`), and original reflection-counter and blank-tape boot constructions are by **maxilism** and licensed under the **Creative Commons Attribution 4.0 International license (CC BY 4.0)**.
- **Upstream attribution & licensing boundary:** Both machines build on the 8-state, 4-symbol Dyck-tree / forest Hydra macro-core architecture and 20-state binary core design introduced by **hzyhhzy** in [`hzyhhzy/busy-beaver-results`](https://github.com/hzyhhzy/busy-beaver-results/tree/e003bff313bb43732f23c32fc07896c8fc6106b6) (`bb20/`, `bb21/`, commit `e003bff313bb43732f23c32fc07896c8fc6106b6`). That upstream repository contains **no `LICENSE` file** (all rights reserved by default). No files, tables, or scripts from `hzyhhzy/busy-beaver-results` are copied or redistributed in this bundle, and our CC BY 4.0 license applies strictly to our own original contributions. See [`SOURCES.md`](SOURCES.md) for full details.
