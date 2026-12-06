# Busy Beaver Lower Bounds for `BB(25, 26, 28, 29, 31, 32)` via LPrSS Self-Reflection

**maxilism**

Six concrete, blank-tape, canonical `1RB`-TNF binary Turing machines establishing unconditional lower bounds for `BB(25)`, `BB(26)`, `BB(28)`, `BB(29)`, `BB(31)`, and `BB(32)` — with a companion extension to `BB(34)` and `BB(35)` — backed by a self-contained Lean 4.36.0 kernel verification suite (`124` theorems total, `87` explicitly `#print axioms`-audited, zero `sorry`, zero `native_decide`, standard axioms only) and a zero-dependency Python 3 verifier.

---

## Main Results

Let $\Sigma(s)$ and $\mathrm{BB}(s) = S(s)$ denote the maximum number of ones left on the tape and maximum number of steps taken, respectively, by a halting $s$-state, $2$-symbol Turing machine started from state `A` on an all-zero two-way infinite tape.

Following the Veblen fast-growing hierarchy convention of hzyhhzy's `bb24-27-30` construction ($\varphi_0(\alpha) = \omega^\alpha$, ordinary Veblen enumeration $\varphi_i$ of common fixed points with $\varphi_2(0) = \zeta_0$):
$$F_0(x) = x + 1, \qquad F_{\alpha+1}(x) = F_\alpha^{\,x+1}(x), \qquad F_\lambda(x) = F_{\lambda[x]}(x) \qquad (x \ge 1),$$
with $\varphi_d(0)[x] = \varphi_{d-1}^{\,x}(0)$ for $d \ge 2$ (full fundamental sequences are stated in [`PROOF.md`](PROOF.md), Section 1.2). Define the single-pass reflection contraction for $d \in \{2, 3, 4\}$:
$$G_d(n) := \left\lfloor \frac{F_{\varphi_d(0)}(n)}{30} \right\rfloor.$$

Discovering a $d$-independent left-to-right self-reflection portal (`J = 9`, sweeping `(10)^K` into $G^{K-1} Z O$ in exactly $8K - 1$ steps without adding any sweep states) inside the `18 + 3d` LPrSS macro-core yields two infinite blank-tape families:
- **Family 1 (`19 + 3d`, 2 passes, direct):** 1-bit reflection counter (`0 -> 1 -> Z`), halting with exact ones count $\Sigma = h_2 + 1$.
- **Family 2 (`20 + 3d`, 4 passes, mirrored):** 2-bit binary reflection counter (`00 -> 01 -> 10 -> 11 -> Z`), halting with exact ones count $\Sigma = h_4 + 1$.

| States $s$ | Machine (`1RB`-TNF) | $d$ | Passes & Counter | Blank-Tape Boot (`A@0`) | Audited Unconditional Lower Bound ($\mathrm{BB}(s) \ge \Sigma(s)$) | Exact Halted Ones |
|---:|---|---:|---|---|---|---|
| **25** | **[`LPRSS25_F2`](tables/lprss25_f2.bbchallenge.txt)** | 2 | 2 passes (`0 -> 1 -> Z`) | `91t` $\to [0,2,4,6,8,10],\; h=8$ | **$> F_{\zeta_0}\!\bigl(G_2(4)\bigr)$** | $\Sigma = h_2 + 1$ |
| **26** | **[`LPRSS26_F4`](tables/lprss26_f4.bbchallenge.txt)** | 2 | 4 passes (`00 -> 01 -> 10 -> 11 -> Z`) | `53t` $\to [0,2],\; h=4$ | **$> F_{\zeta_0}\!\bigl(G_2(G_2(17))\bigr)$** | $\Sigma = h_4 + 1$ |
| **28** | **[`LPRSS28_F2`](tables/lprss28_f2.bbchallenge.txt)** | 3 | 2 passes (`0 -> 1 -> Z`) | `91t` $\to [0,3,6,9,12,15],\; h=8$ | **$> F_{\varphi_3(0)}\!\bigl(G_3(4)\bigr)$** | $\Sigma = h_2 + 1$ |
| **29** | **[`LPRSS29_F4`](tables/lprss29_f4.bbchallenge.txt)** | 3 | 4 passes (`00 -> 01 -> 10 -> 11 -> Z`) | `53t` $\to [0,3],\; h=4$ | **$> F_{\varphi_3(0)}\!\bigl(G_3(G_3(61))\bigr)$** | $\Sigma = h_4 + 1$ |
| **31** | **[`LPRSS31_F2`](tables/lprss31_f2.bbchallenge.txt)** | 4 | 2 passes (`0 -> 1 -> Z`) | `91t` $\to [0,4,8,12,16,20],\; h=8$ | **$> F_{\varphi_4(0)}\!\bigl(G_4(4)\bigr)$** | $\Sigma = h_2 + 1$ |
| **32** | **[`LPRSS32_F4`](tables/lprss32_f4.bbchallenge.txt)** | 4 | 4 passes (`00 -> 01 -> 10 -> 11 -> Z`) | `53t` $\to [0,4],\; h=4$ | **$> F_{\varphi_4(0)}\!\bigl(G_4(G_4(79))\bigr)$** | $\Sigma = h_4 + 1$ |

### Context Against Upstream Baselines and $d = 5$ Extension (`BB(34)`, `BB(35)`)

- **Unconditional vs. `I3`-conditional bounds at `25` and `26` states:** All six bounds above are proved **unconditionally** (requiring only transfinite induction up to $\varphi_d(0)$, well inside ZFC and without large-cardinal hypotheses), strictly exceeding hzyhhzy's unconditional LPrSS baselines at `24`, `27`, and `30` states ($F_{\zeta_0}(5)$, $F_{\varphi_3(0)}(5)$, and $F_{\varphi_4(0)}(5)$). For `BB(25)` and `BB(26)`, hzyhhzy's `laver-table-atlas` separately proves conditional bounds $\mathrm{BB}(25) > q(6, 3)$ and $\mathrm{BB}(26) > q(17, 5)$ **under the rank-into-rank large-cardinal axiom `I3`**; the bounds here require no such hypothesis.
- **Companion $d = 5$ generalization (`BB(34)` and `BB(35)`):** Because $d + 1 = 6 > 5$ exceeds the $5m \le h$ width margin used for $d \in \{2, 3, 4\}$, adapting the width margin to $6m \le h$ yields $c_5 = 13/12$, threshold $h \ge 11{,}304$, reflection threshold $K \ge 2400$, and $G_5^{(36)}(n) := \lfloor F_{\varphi_5(0)}(n)/36 \rfloor$. The same `19 + 3d` (`F2`) and `20 + 3d` (`F4`) constructions give $\mathrm{BB}(34) \ge \Sigma(34) > F_{\varphi_5(0)}(G_5^{(36)}(4))$ and $\mathrm{BB}(35) \ge \Sigma(35) > F_{\varphi_5(0)}(G_5^{(36)}(G_5^{(36)}(151)))$ (detailed in [`PROOF.md`](PROOF.md), Section 6, and checked arithmetically in [`verify.py`](verify.py)).

---

## Canonical `1RB`-TNF Transition Tables

Every table starts in state `A` (`0`) at cell `0` on the all-zero tape, visits states in strict `1RB`-TNF first-occurrence order (`A..Y` = `0..24`, `a..g` = `25..31`), and has a single explicit halt slot at `(Q-1, 1)` writing `0` (`0RZ` for `F2`, `0LZ` for mirrored `F4`), clearing all left counter bits at halt so $\Sigma = h_{\text{final}} + 1$.

### Family 1 (`19 + 3d`, 2-Pass Direct)

- **`LPRSS25_F2`** (25 states, $d = 2$) — [`tables/lprss25_f2.bbchallenge.txt`](tables/lprss25_f2.bbchallenge.txt):
  ```text
  1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0LY0LQ_1RL1RV_1RU1RX_0RB0LS_1RJ0RV_1RW0RZ
  ```
- **`LPRSS28_F2`** (28 states, $d = 3$) — [`tables/lprss28_f2.bbchallenge.txt`](tables/lprss28_f2.bbchallenge.txt):
  ```text
  1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0Lc0LQ_1RL1RV_1RU1RX_0RB0LS_1RY0RV_1Ra1Rb_1RL1RY_1RJ0RY_1RW0RZ
  ```
- **`LPRSS31_F2`** (31 states, $d = 4$) — [`tables/lprss31_f2.bbchallenge.txt`](tables/lprss31_f2.bbchallenge.txt):
  ```text
  1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0Lf0LQ_1RL1RV_1RU1RX_0RB0LS_1RY0RV_1Ra1Rb_1RL1RY_1Rc0RY_1Rd1Re_1RL1Rc_1RJ0Rc_1RW0RZ
  ```

### Family 2 (`20 + 3d`, 4-Pass Mirrored)

- **`LPRSS26_F4`** (26 states, $d = 2$) — [`tables/lprss26_f4.bbchallenge.txt`](tables/lprss26_f4.bbchallenge.txt):
  ```text
  1RB1RF_1LC1RA_0LL1LD_0LE0LT_1RF0LQ_1RG0RA_1RI0RH_1LG1RG_0LJ0LN_1RL0LK_1LT1LJ_0LI1RM_1RL1RX_1LS1LO_1LN1LP_1LQ0LO_1LR1LE_1LS1LQ_0RA1LM_0RU1LK_0RG1RV_0RW0RU_0RY0RG_0LC0RM_1LC0Ra_1LX0LZ
  ```
- **`LPRSS29_F4`** (29 states, $d = 3$) — [`tables/lprss29_f4.bbchallenge.txt`](tables/lprss29_f4.bbchallenge.txt):
  ```text
  1RB1RF_1LC1RA_0LL1LD_0LE0LT_1RF0LY_1RG0RA_1RI0RH_1LG1RG_0LJ0LN_1RL0LK_1LT1LJ_0LI1RM_1RL1RX_1LS1LO_1LN1LP_1LQ0LO_1LR1Lb_1LS1LQ_0RA1LM_0RU1LK_0RG1RV_0RW0RU_0Rc0RG_0LC0RM_1La1LE_1LS1LY_1LY0LQ_1LC0Rd_1LX0LZ
  ```
- **`LPRSS32_F4`** (32 states, $d = 4$) — [`tables/lprss32_f4.bbchallenge.txt`](tables/lprss32_f4.bbchallenge.txt):
  ```text
  1RB1RF_1LC1RA_0LL1LD_0LE0LT_1RF0LY_1RG0RA_1RI0RH_1LG1RG_0LJ0LN_1RL0LK_1LT1LJ_0LI1RM_1RL1RX_1LS1LO_1LN1LP_1LQ0LO_1LR1Lb_1LS1LQ_0RA1LM_0RU1LK_0RG1RV_0RW0RU_0Rf0RG_0LC0RM_1La1LE_1LS1LY_1Lc0LQ_1Ld1Le_1LS1Lc_1LY0Lc_1LC0Rg_1LX0LZ
  ```

---

## Reproducing Verification

### Full Lean 4.36.0 + Python Verification (Cold Start)

With **Lean 4.36.0** (matching [`lean-toolchain`](lean-toolchain)) and **Python 3.10+** on `PATH`, run from this directory:

```sh
./verify.sh
```

(Or set `LEAN=/path/to/lean ./verify.sh`, or run `python3 -IB verify.py --with-lean`.)

`verify.sh` compiles all three Lean modules (`MacroReturnKernel.lean`, `LPrSSMacro.lean`, `BB25_32_Proofs.lean`) from cold start with `-DwarningAsError=true` inside a fresh temporary directory removed automatically on exit (leaving zero `.olean` or `.pyc` files in the working tree), audits all `87` `#print axioms` directives (`⊆ {propext, Classical.choice, Quot.sound}`, `3` axiom-free), checks Lean source hygiene (zero `sorry`, `axiom`, `native_decide`, `admit`, `unsafe`, `implemented_by`), checks exact table-to-Lean equality, and runs the standalone Python verification suite (`~16s` total).

### Fast Pure-Python Check Only

```sh
python3 -IB verify.py
```

Runs in `~1.4s` using only the Python standard library.

---

## Directory Layout

| Path | Description |
|---|---|
| [`README.md`](README.md) | Overview, main results, canonical `1RB`-TNF tables, and replay instructions |
| [`PROOF.md`](PROOF.md) | Complete mathematical proof (including pointwise Veblen FGH monotonicity, `J = 9` portal, amplification lemma, $d = 5$ extension, and Lean 4 theorem map) |
| [`SOURCES.md`](SOURCES.md) | Provenance, upstream attribution (`hzyhhzy`), and license boundaries |
| [`lean-toolchain`](lean-toolchain) | Pinned Lean toolchain (`leanprover/lean4:v4.36.0`) |
| [`verify.sh`](verify.sh) | Portable cold-start Lean 4.36.0 + Python verifier (temp build dir, zero residue) |
| [`verify.py`](verify.py) | Standalone zero-dependency Python 3.10+ verifier & `#print axioms` auditor |
| [`tables/`](tables/) | Canonical `1RB`-TNF BBChallenge strings for all 6 Lean-verified champions |
| [`lean/MacroReturnKernel.lean`](lean/MacroReturnKernel.lean) | Framed TM execution kernel (`Path`, `RunInBounds`, `haltLift`, `slideR`/`slideL`) & pure Lean `1RB`-TNF parser (`19` theorems) |
| [`lean/LPrSSMacro.lean`](lean/LPrSSMacro.lean) | Parametric `lprssMacro d` (`23 + 4d` rules), structural left-wall invariants, sound bisimulation checkers, all-$K$ `J = 9` portal & halt induction lemmas, `countOnes`, and 633-step `d = 2` Pass 1 (`42` theorems) |
| [`lean/BB25_32_Proofs.lean`](lean/BB25_32_Proofs.lean) | Direct kernel proofs on all 6 canonical `1RB`-TNF tables + concrete `1,629`-step `LPRSS26_F4` Pass 1 & Visit 1 + `87` `#print axioms` audits (`63` theorems) |

---

## Attribution and License

- **Original material (`© 2026 maxilism`):** The original exposition (`README.md`, `PROOF.md`, `SOURCES.md`), Lean 4 formalization (`lean/*.lean`), verification scripts (`verify.sh`, `verify.py`), self-reflection portal hooks, binary reflection counters, blank-tape boot constructions, pointwise Veblen FGH monotonicity proof, reflected-pass amplification lemmas, and $d = 5$ extension are by **maxilism** and licensed under the **Creative Commons Attribution 4.0 International license (CC BY 4.0)**.
- **Upstream attribution & licensing boundary:** The underlying `18 + 3d` binary LPrSS macro-core architecture (`local(d)` pair-actions, bounded-width sequence encoding, and Sections 1–6 Veblen descent/simulation framework) originates from **hzyhhzy** in [`hzyhhzy/busy-beaver-results`](https://github.com/hzyhhzy/busy-beaver-results/tree/e003bff313bb43732f23c32fc07896c8fc6106b6) (`bb24-27-30/`, commit `e003bff313bb43732f23c32fc07896c8fc6106b6`). That upstream repository contains **no `LICENSE` file** (all rights reserved by default). Zero files, scripts, tables, or prose from `hzyhhzy/busy-beaver-results` are copied or redistributed in this bundle, and our CC BY 4.0 license applies strictly to our own original contributions. See [`SOURCES.md`](SOURCES.md) for full details.
