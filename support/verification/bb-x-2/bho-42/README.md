# Busy Beaver Lower Bound for `BB(42)` via Destructive-`#` Buchholz / Pair-Sequence Macro-Core (`BB42_BHO_TNF`)

**maxilism**

A concrete, 100% original, blank-tape, canonical `1RB`-TNF 42-state binary Turing machine establishing an unconditional lower bound above $\psi_0(\Omega_1 \uparrow\uparrow 4)$ (in Buchholz's 1986/1987 ordinal collapsing system, well beyond $\mathrm{LVO} = \psi_0(\Omega_1 \uparrow\uparrow 3)$ and $\Gamma_0 = \psi_0(\Omega_1 \uparrow\uparrow 2)$), backed by a single self-contained Lean 4.36.0 proof file (`95/95` public theorems `#print axioms`-audited, zero external imports, zero `sorry`, zero `native_decide`, standard axioms only) and a standard-library Python 3.10+ verifier.

---

## Main Result

Let $\Sigma(s)$ and $\mathrm{BB}(s) = S(s)$ denote the maximum number of ones left on the tape and maximum number of steps taken, respectively, by a halting $s$-state, $2$-symbol Turing machine started from state `A` on an all-zero two-way infinite tape.

Let $f_\alpha$ denote the standard Wainer fast-growing hierarchy ($f_0(n) = n + 1$, $f_{\alpha+1}(n) = f_\alpha^n(n)$, $f_\lambda(n) = f_{\lambda[n]}(n)$) and $F_\alpha$ the shifted fast-growing hierarchy ($F_0(n) = n + 1$, $F_{\alpha+1}(n) = F_\alpha^{n+1}(n)$, $F_\lambda(n) = F_{\lambda[n]}(n)$), using Buchholz's (1986/1987) collapsing function $\psi_0$ ($\psi_1(\gamma) = \omega^{\Omega_1 + \gamma}$, so $\psi_0(\Omega_1) = \varepsilon_0$, $\psi_0(\Omega_1^2) = \zeta_0$, $\psi_0(\Omega_1 \uparrow\uparrow 2) = \Gamma_0$, $\psi_0(\Omega_1 \uparrow\uparrow 3) = \mathrm{LVO}$, and $\sup_k \psi_0(\Omega_1 \uparrow\uparrow k) = \psi_0(\varepsilon_{\Omega_1 + 1}) = \mathrm{BHO}$). Note that $F_\alpha(n) \ge f_\alpha(n)$ for every ordinal $\alpha$ and every $n \ge 1$.

**Theorem (`BB42_BHO_TNF`, proved in [`PROOF.md`](PROOF.md) and kernel-checked in [`BB42.lean`](BB42.lean)):** Starting from `A@0` on the all-zero infinite tape `0^∞`, the 42-state machine **`BB42_BHO_TNF`** halts unconditionally (provable in $\mathrm{ID}_1$) with exact final ones count $\Sigma(\mathtt{BB42}) = 2 \cdot \mathrm{final\_\#}$ satisfying the two-sided bound
$$F_{\psi_0(\Omega_1 \uparrow\uparrow 4) + 1}\!\Bigl(F_{\varphi_{\omega^{\omega+2}}(0) + 1}\!\bigl(F_{\zeta_0 + 1}(F_{\varepsilon_0}(F_{\omega+1}(8)))\bigr)\Bigr) \;<\; \Sigma(\mathtt{BB42}) \;<\; F_{\psi_0(\Omega_1 \uparrow\uparrow 5)}(21).$$
In particular, since every halting step writes at most one new `1` and $F_\alpha(n) \ge f_\alpha(n)$:
$$\mathrm{BB}(42) \;\ge\; \Sigma(42) \;>\; F_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10) \;\ge\; f_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10).$$

---

## Canonical `1RB`-TNF Table (`BB42_BHO_TNF`)

Machine file: [`bb42.bbchallenge.txt`](bb42.bbchallenge.txt) (`42` states `A..Y, a..q`, `Z = HALT`, `84/84` transitions defined, `A0 = 1RB`, unique explicit halt `U0 = 1LZ` at `(20, 0)`, strict `1RB`-TNF first-visit order `0..41` reached by step `944`).

```text
1RB1RA_0LC1LB_1RD1LD_1LA1LE_0LF0LC_1RG1LI_0RH0LF_0RL1RG_1LJ0La_1RL1LK_0LJ1Lq_1LM1RH_0LI1RN_1La1RO_1RN0RP_0RQ0RQ_1RU0RR_0RS0RS_0RT1RV_0Lq1LQ_1LZ1RS_1LS0RW_0Lj0RX_1LY1LY_1LE0Ll_0Lo0Rb_1Lc1RH_0Ld0Rh_0Le1Lc_0Lf1Ld_0Lg0RO_0Rh1Ri_0Rg1Rg_0Rg0RS_1Lk0RM_1Rb1LX_0Lm1Ln_1Lj1Ll_0Ll0Rh_0Lp1La_1RN1Lo_0LK0RG
```

### Architecture and Blank-Tape Milestones

`BB42_BHO_TNF` compiles an original 15-state, 4-symbol destructive-`#` Buchholz / Pair-Sequence macro-TM (`BPSS_H15_s1`, `50` active non-halting + `1` halt = `51` active transitions, `43` canonical fused windows) into a 38-state binary core (`E..Y, a..q`, indices `4..41`) plus 4 boot states (`A..D`, indices `0..3`) reusing a single dead core slot `E1 = (4, 1) -> 0LC` (the sole core-to-boot edge, dynamically unreachable after boot exit):

| Milestone | Binary Step | Macro State / Configuration | Verification |
|---|---:|---|---|
| **Boot Exit** | `495 -> 496` | `D1 -> 1LE` hands off to live core slot `E0 -> 0LF`; `{0..3}` and `E1` are never touched thereafter | `bb42_boot_495`, `bb42_boot_exit`, `bb42_core_closed_except_E1` |
| **Turn 0** | `508` | Spotless `40`-bit span `[-34..5]` (zero stray marks on `0^∞`): `([[[[[[` $= \psi_0(\Omega_1 \uparrow\uparrow 5)$, `fuel = 1` | `bb42_boot_to_turn0`, `bb42_handoff_495_to_508_avoiding` |
| **Full `1RB`-TNF** | `944` | All `42/42` states visited in strict order `[0, 1, ..., 41]` | `bb42_tnf_visits_all_42` |
| **Turn 1** | `1,052` | `([[[[[((` $= \psi_0(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^{\omega^\omega}}}})$, `fuel = 1` (`5` outer `[`s untouched) | `bb42_to_turn1`, `bb42_after_495_to_turn1_avoiding` |
| **Turn 36** | `25,338` / `25,344` | `#`-free 27-node encoding with `([[[[[` prefix untouched ($> \psi_0(\Omega_1 \uparrow\uparrow 4)$) and **`fuel = 10`** (`##########`) | `bb42_to_turn36_fuel7`, `bb42_to_turn36_canonical`, `bb42_after_495_to_turn36_avoiding` |
| **Turn 37** | `30,624` | 2-tree closed forest $T_0 \frown \texttt{([[[}$ ($|T_0| > \psi_0(\Omega_1 \uparrow\uparrow 4) \cdot \omega^{\omega+1}$) | [`PROOF.md`](PROOF.md) §4.2, [`verify.py`](verify.py) |
| **Turn 300** | `698,706` | 24-tree sorted-`OT` closed forest $T_0 \frown T_1 \frown \cdots \frown T_{23}$ (`T_0 > \psi_0(\Omega_1\uparrow\uparrow 4)`, `T_1 > \varphi_{\omega^{\omega+2}}(0)`, `T_{23}..T_{15}` feed exact `k_14 = 166` into `T_14` $\to$ `k_13 > F_{\omega+1}(8)`) | [`PROOF.md`](PROOF.md) §4.2 & §6, [`verify.py`](verify.py) |

---

## Reproducing Verification

With **Lean 4.36.0** (`lean` on `PATH`, or set `LEAN=/path/to/lean`) and **Python 3.10+**, run from this directory:

```sh
python3 -IB verify.py
```

`verify.py` uses only the Python standard library and leaves zero build residue (compiling [`BB42.lean`](BB42.lean) with `lean -DwarningAsError=true` inside a temporary directory deleted automatically on exit):
1. Checks [`bb42.bbchallenge.txt`](bb42.bbchallenge.txt) matches [`BB42.lean`](BB42.lean) verbatim, has `42` states, `0` undefs, `A0 = 1RB`, unique halt `U0 = 1LZ`, and visits `0..41` in strict `1RB`-TNF order by step `944`.
2. Compiles [`BB42.lean`](BB42.lean) cold-start (`-DwarningAsError=true`, `~8–10s`) and audits all `95/95` `#print axioms` lines (rejecting `sorryAx`, `Lean.ofReduceBool`, or any non-standard axiom).
3. Independently replays all `43/43` fused macro windows on `BB42_BHO_TNF`, verifies Turn 0 (`step 508`), Turn 1 (`step 1,052`), Turn 36 (`fuel = 7 / 10`), Turn 37, and Turn 300 (`24`-tree closed forest) in 100% lockstep with $\Phi(w, n)$, checks closed-form $\Phi$ across all `465` trees ($N \le 5$) + landmarks including the $n = 0$ identity no-op, checks sorted-`OT` closure (`609` trees $N \le 6$), checks all `18` Buchholz (1986/1987) landmarks and base FGH recurrences, and verifies `23` literal binary halts confirming $\Sigma = 2 \cdot \mathrm{final\_\#}$.

---

## Directory Layout (5 Files)

| File | Description |
|---|---|
| [`README.md`](README.md) | Overview, canonical `1RB`-TNF table, milestones, two-sided bounds, and replay command |
| [`PROOF.md`](PROOF.md) | Complete self-contained mathematical proof (Theorems 1–5) and Lean 4 theorem map |
| [`bb42.bbchallenge.txt`](bb42.bbchallenge.txt) | Single-line canonical `1RB`-TNF 42-state transition table (`BB42_BHO_TNF`) |
| [`BB42.lean`](BB42.lean) | Single self-contained Lean 4.36.0 formalization (`95/95` public theorems, zero external imports, `#print axioms`-audited) |
| [`verify.py`](verify.py) | Standalone stdlib-only Python 3.10+ cold-start Lean + binary + math verifier (zero residue) |

---

## Attribution and License

© 2026 **maxilism**. Licensed under the **Creative Commons Attribution 4.0 International License (CC BY 4.0)**.

This `BB(42)` construction (`BPSS_H15_s1` macro-TM, 38-state binary core, 4-state dead-slot-reusing boot, canonical `1RB`-TNF machine `BB42_BHO_TNF`, mathematical proof, Lean 4.36.0 formalization, and verification suite) is **100% original**; zero third-party code or transition tables are reused. The underlying ordinal collapsing theory and pair-sequence notation follow W. Buchholz (1986, *Ann. Pure Appl. Logic* **32**:195–207; 1987, *Ann. Pure Appl. Logic* **33**:131–155) and the Bashicu Matrix / Pair Sequence literature.
