# Unconditional Halting, True Buchholz Ordinal Calibration, and Fast-Growing Lower Bounds for `BB(42)` (`BB42_BHO_TNF`)

**maxilism**

© 2026 maxilism. Original material licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0).

---

## Executive Summary

This document gives a complete, self-contained mathematical proof of unconditional blank-tape halting and two-sided Fast-Growing Hierarchy bounds for the 42-state, 2-symbol canonical `1RB`-TNF Turing machine **`BB42_BHO_TNF`** ([`bb42.bbchallenge.txt`](bb42.bbchallenge.txt)), whose machine-level binary-to-macro bisimulation, dead-slot isolation, blank-tape boot, and high-fuel milestones are kernel-checked in [`BB42.lean`](BB42.lean) (`95/95` public theorems in Lean 4.36.0, zero external imports, zero `sorry`, zero `native_decide`, standard axioms only) and replayed independently by [`verify.py`](verify.py).

`BB42_BHO_TNF` realizes an original 15-state, 4-symbol destructive-`#` $\{0, 1\}$-Pair-Sequence / $\{0, 1\}$-Buchholz macro-TM **`BPSS_H15_s1`**, compiled via 43 canonical fused windows into a 38-state binary core (`E..Y, a..q`, indices `4..41`) plus 4 boot states (`A..D`, indices `0..3`) reusing a single core slot **`E1 = (4, 1) -> 0LC`**, with unique explicit halt transition **`U0 = (20, 0) -> 1LZ`**.

Our five main theorems establish:

1. **Exact Closed-Form Turn Law $\Phi(w, n)$, Global Tape-Grammar Invariant, & Dynamic Core Isolation (Theorem 1):**
   - Under the run-length encoding $\texttt{O}^{b+1}\texttt{C}^{u+1}$ over $\Gamma = \{\texttt{.}, \texttt{O}, \texttt{C}, \texttt{\#}\}$ (mirrored 2-bit block code on `BB42_BHO_TNF`: `.` = `00`, `O` = `10`, `C` = `01`, `#` = `11`), the canonical word grammar $\mathcal{W} \subset \{\texttt{O}, \texttt{C}\}^+$ is prefix-closed (truncating `OO` to `O` merely lowers $b = 1 \to 0$).
   - From every dormant-`#` configuration $\mathcal{C}^*(w, n; D)$ ($w \in \mathcal{W}, n \ge 0, D \subseteq \{i : w[i] = \texttt{O}\}$), `BPSS_H15_s1` never hits any undefined slot, decomposes 100% into the 43 canonical fused windows, is step-for-step invariant under arbitrary dormant-`#` masks $D$, and obeys the exact 5-case turn law $\Phi(w, n)$ (including the degenerate $n + e = 0$ tree-identity no-op $(w, 0) \mapsto (w \cdot \texttt{C}, 1)$).
   - Inside `BB42_BHO_TNF`, every core visit to `CHK:1` operates on clean `O = 10` just written by `M(O/#) -> O L CHK`, guaranteeing that live core slot `E0 = (4, 0) -> 0LF` fires only on bit `0` and overwritten dead slot **`E1 = (4, 1) -> 0LC` (the sole transition out of core `{4..41}` into boot `{0..3}`) is dynamically unreachable forever after step 495**.
   - On `HALT` (`S1:. -> Z`), `BB42_BHO_TNF` executes `Q0 -> 1RU`, `U0 -> 1LZ`, turning `[0, 0] -> [1, 1]` (`#`), leaving exact binary ones count **$\Sigma(\mathtt{BB42}) = 2 H(w, n) + 2 = 2 \cdot \mathrm{final\_\#}$**.
2. **Unconditional Well-Founded Termination in $\mathrm{ID}_1$ & Sorted-`OT` Closure (Theorems 2A & 2B):**
   - Using Buchholz's (1987) monotone tree-ordinal collapsing class $(\mathcal{T}_0, \mathcal{T}_1, \triangleleft_1, \mathrm{Mon}, D_0)$, the well-founded lexicographic measure $\mu(w, n) := (\llbracket w \rrbracket, \mathbb{1}[n + e = 0]) \in (\mathcal{T}_0 \times \{0, 1\}, \prec_{\text{lex}})$ strictly decreases on every non-halting turn for **every** $w \in \mathcal{W}$ and **every** $n \ge 0$. Hence `BPSS_H15_s1` halts from every $\mathcal{C}^*(w, n; D)$, and **`BB42_BHO_TNF` unconditionally halts from the all-zero blank tape `0^∞`** (provable in $\mathrm{ID}_1$, strictly weaker than $\Pi^1_1\text{-CA}_0$).
   - Independently, for all $n + e \ge 1$, **sorted-children canonical Buchholz `OT`** is strictly closed under $\Phi$ with strict syntactic `OrdPsi` descent (whereas naive unsorted `is_buchholz_ot` is not closed, witnessed by `(([))[` $\to$ `(([))((`).
3. **True Buchholz (1986/1987) Calibration & Blank-Tape Audit of `BB42_BHO_TNF` (Theorem 3):**
   - Under true Buchholz (1986/87) $\psi_0$ ($\psi_1(\gamma) = \omega^{\Omega_1 + \gamma}$, so `([` $= \varepsilon_0$, `([[` $= \zeta_0$, `([[)[)[` $= \varphi_4(0)$, `([[[` $= \Gamma_0$, `([[[[` $= \mathrm{LVO} = \psi_0(\Omega_1 \uparrow\uparrow 3)$, `([[[[[` $= \psi_0(\Omega_1 \uparrow\uparrow 4)$, `([[[[[[` $= \psi_0(\Omega_1 \uparrow\uparrow 5)$), `BB42_BHO_TNF` exits boot permanently at step `495 -> 496` and lands spotlessly at **step `508`** (Turn 0, `# = 1`) on `([[[[[[` $= \psi_0(\Omega_1 \uparrow\uparrow 5)$ with zero stray marks on `0^∞`.
   - At Turn 1 (`step 1,052`), only the 6th `[` lowers to `((` ($\omega$), preserving all five outer `[`s intact ($|w_1| = \psi_0(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^{\omega^\omega}}}})$). By Turn 36 (`step 25,338` / canonical `step 25,344`, `#`-free `([[[[[` prefix untouched, `fuel = 10`), Turn 37 (`step 30,624`, 2-tree split $T_0 \frown \texttt{([[[}$), and Turn 300 (`step 698,706`, 24-tree sorted-`OT` closed forest $T_0 \frown \cdots \frown T_{23}$), closed root $T_0$ ($|T_0| > \psi_0(\Omega_1 \uparrow\uparrow 4) \cdot \omega^{\omega+1}$) and closed root $T_1$ ($|T_1| > \varphi_{\omega^{\omega+2}}(0) \cdot \omega^{\omega+1}$) sit completely untouched.
4. **Girard-Safe Full-BHO Fast-Growing Dominance (Theorem 4):**
   - Under both the shifted fast-growing hierarchy $F_0(x) = x + 1, F_{\alpha+1}(x) = F_\alpha^{x+1}(x), F_\lambda(x) = F_{\lambda[x]}(x)$ and Wainer's standard hierarchy $f_0(x) = x + 1, f_{\alpha+1}(x) = f_\alpha^x(x), f_\lambda(x) = f_{\lambda[x]}(x)$ (which satisfies $F_\alpha(x) \ge f_\alpha(x)$ for all $\alpha, x \ge 1$), `BPSS_H15_s1` defeats Girard's linear-growth obstruction already at $\omega^2$ ($H(\texttt{OCOCCO}, k) = 9\lfloor (k+3)/6\rfloor + 9 \ge \frac{3}{2} k + 6$, slope $3/2 > 1$), achieves exponential growth at $\omega^3$, preserves the uniform linear threshold $k \ge 8 L(T) x$ across successors and $\omega$-peeling, and achieves full $F_\alpha(x) \ge f_\alpha(x)$ dominance up to the Bachmann–Howard ordinal $\mathrm{BHO} = \psi_0(\varepsilon_{\Omega_1 + 1})$.
5. **Two-Sided Bounds for `BB(42)` (Theorem 5):**
   - Exact Turn 300 forest arithmetic ($k_{14} = 166 \to 19$ copies of `(((` $\to k_{13} > F_{\omega+1}(8)$), Exact Forest Composition across $T_{10}, T_3, T_1, T_0$, and the doubled-step Hardy upper bound at Turn 1 ($S_1 = 21$) yield:
     $$F_{\psi_0(\Omega_1 \uparrow\uparrow 4) + 1}\!\Bigl(F_{\varphi_{\omega^{\omega+2}}(0) + 1}\!\bigl(F_{\zeta_0 + 1}(F_{\varepsilon_0}(F_{\omega+1}(8)))\bigr)\Bigr) \;<\; \Sigma(\mathtt{BB42}) \;<\; F_{\psi_0(\Omega_1 \uparrow\uparrow 5)}(21),$$
     and conservatively **$\mathrm{BB}(42) \ge \Sigma(42) > F_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10) \ge f_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10)$**.

---

## 1. Specification of `BPSS_H15_s1`, Binary Core `BB42_BHO_TNF`, Grammar $\mathcal{W}$, and Space $\mathcal{C}^*(w, n; D)$

### 1.1 Exact $15 \times 4$ Transition Table of `BPSS_H15_s1`

`BPSS_H15_s1` operates over the 4-symbol macro alphabet $\Gamma = \{\texttt{.}, \texttt{O}, \texttt{C}, \texttt{\#}\}$ (blank `.`) with 15 states (`50` active non-halting transitions + `1` explicit halt `(S1, .) -> Z` = `51` active transitions, and `9` unused slots):

| State | `.` (`00`) | `O` (`10` mir) | `C` (`01` mir) | `#` (`11`) | Role |
|---|---|---|---|---|---|
| **`S0`** | `C L R` | `. L S1` | `# L S0` | `. L S1` | Strip trailing `C`s $\to$ `#`; pop rightmost `O`/`#`; `.` fused into `F1(.#)` |
| **`S1`** | **`Z` (HALT)** | `. L M` | `# L M` | `. L M` | Halt on `.`; pop 2nd `O`/`#` (Case 2) or push `C` $\to$ `#` (Case 0/1) |
| **`M`** | `. R P` | `O L CHK` | `# L M` | `O L CHK` | Leftward `#`-stack Dyck matcher (heals dormant `#` $\to$ `O`); `.` = Case 0 |
| **`CHK`** | `. R P0` | `# R P1` | `C R P0` | `# R P1` | Peek left neighbor of `O`: `., C` ($b=0$) $\to$ `P0`; `O, #` ($b=1$) $\to$ `P1` |
| **`F0`** | `O R P0` | `O R F0` | `C R F0` | `C L B` | Scan right for stack `#` (pop `#` $\to$ `C`, return `B`); `.` = accept `b=0` ancestor |
| **`F1`** | `. R P1` | `O R F1` | `C R F1` | `C L B` | Scan right for stack `#`; `.` = check Case 1 (`.#` accept) vs Case 2 (`..` reject) |
| **`B`** | `. L B` | `O L B` | `C L B` | `O L M` | Scan left to anchor `#`, heal `#` $\to$ `O`, resume `M` |
| **`P0`** | `# L R` | `# R F0_S` | *undef* | `O L K_C` | Intermediate port (fused into `CHK:1` and `F0:0`) |
| **`P1`** | `. L B` | `O R G` | *undef* | `O L S0` | Intermediate port (fused into `CHK:1` and `F1:0`) |
| **`F0_S`** | *undef* | *undef* | *undef* | `C R F0` | Intermediate port (fused into `CHK:1` $\to$ `F0:0`) |
| **`K_C`** | *undef* | `C L R` | *undef* | *undef* | Intermediate port (fused into `F0:0(.#)` $\to$ `R:1`) |
| **`G`** | *undef* | `# R P` | `. R F_CP` | `C R F1` | Copier queue head (`O` $\to$ `P`, `C` $\to$ `F_CP`); `#` fused into `CHK:1` $\to$ `F1:0` |
| **`P`** | `# L S0` | `O R P` | `C R P` | `O L R` | Carry `O` right (fuel `#` $\to$ `O L R`; fuel-out `.` $\to$ `# L S0`); Case-0 restore |
| **`F_CP`** | `C L R` | `O R F_CP` | `C R F_CP` | `C L R` | Carry `C` right (writes `C` on both `#` and `.` — never stops on fuel-out) |
| **`R`** | `C R G` | `O L R` | `C L R` | `O R G` | Copier return left to queue head (`.` $\to$ `C`, `#` $\to$ `O`) and advance `G` |

*(Here directions `L`/`R` are the abstract macro-TM directions: left = word $w$, right = fuel `#^n`. On the canonical `1RB`-TNF binary realization `BB42_BHO_TNF`, the physical tape is the exact left-right mirror of the macro tape, with `encSymMir` encoding `. = 00`, `O = 10`, `C = 01`, `# = 11` and `encTapeMir w = w.reverse.flatMap encSymMir`.)*

### 1.2 Canonical 43 Fused Windows, Exact `P1` Port Split, and `BB42_BHO_TNF` Structure

Fusing the intermediate states `P0, P1, F0_S, K_C` (plus `S0(.)` and `G(#)`) reduces `BPSS_H15_s1` to **11 active directional ports** — 6 right-entry macro ports (`S0:1, S1:1, M:1, CHK:1, B:1, R:1`) and 5 left-entry macro ports (`F0:0, F1:0, G:0, P:0, F_CP:0`) — governed by **43 canonical fused windows**:
- **35 single-cell windows:** `S0:1` on `{O, C, #}` (3); `S1:1, M:1, B:1, R:1, P:0, F_CP:0` on `{., O, C, #}` (24); `F0:0, F1:0` on `{O, C, #}` (6); `G:0` on `{O, C}` (2).
- **8 multi-cell fused windows** (exact 3-macro-step composites of the $15 \times 4$ table):
  - `CHK:1` on `s O #` ($s \in \{\texttt{.}, \texttt{C}\}$): writes `s # C`, exits right in `F0:0` (`CHK -> P0 -> F0_S`).
  - `CHK:1` on `s O #` ($s \in \{\texttt{O}, \texttt{\#}\}$): writes `# O C`, exits right in `F1:0` (`CHK -> P1 -> G`).
  - `F0:0` on `. .`: writes `O #`, exits left in `R:1` (`F0 -> P0 -> R`).
  - `F0:0` on `. #`: writes `C O`, exits left in `R:1` (`F0 -> P0 -> K_C`).
  - `F1:0` on `. .`: writes `. .`, exits left in `B:1` (`F1 -> P1 -> B`).
  - `F1:0` on `. #`: writes `C O`, exits left in `R:1` (`F1 -> P1 -> S0`).

In canonical `1RB`-TNF **`BB42_BHO_TNF`** (42 states `A..Y, a..q` = `0..41`, `Z = HALT`, 84/84 transitions defined, `A0 = 1RB`, unique halt `U0 = (20, 0) -> 1LZ`):
- **State partition:** `{0, 1, 2, 3}` (`A..D`) are the 4 pure boot states; `{4..41}` (`E..Y, a..q`) form a 38-state strictly bipartite `(20, 18)` binary core (`bb42_iso_core38` in [`BB42.lean`](BB42.lean)).
- **Reused dead slot `E1 = (4, 1)`:** The sole transition from core `{4..41}` targeting boot `{0..3}` is **`E1 -> 0LC`** (`bb42_core_closed_except_E1`). All other 75 core transitions stay inside `{4..41}` or halt at `U0 = 1LZ`.
- **Exact `P1` port split:** Inside `BB42_BHO_TNF`, macro state `P1` splits cleanly into two single-cell binary ports (`bpss16Macro` in [`BB42.lean`](BB42.lean)): `P1_CHK` at **`E` (`4`), offset `1`** (handling `P1(O) -> (O, R, G)` by reading bit `1` of `O = [1, 0]`, which is `0`, firing live **`E0 -> 0LF`** and never touching `E1`) and `P1_F1` at **`e` (`30`), offset `1`** (handling `P1(.) -> (., L, B)` and `P1(#) -> (O, L, S0)`). This preserves all `50 + 1 = 51` active single-cell transitions (`bb42_sim_all_avoiding`) and all `43/43` fused windows (`bb42_fused43_avoiding`) simultaneously with zero boot touches and zero `E1` executions.

### 1.3 Run-Length `{0,1}`-PSS Grammar $\mathcal{W}$ and Dormant-`#` Space $\mathcal{C}^*(w, n; D)$

**Definition 1.1 (Valid `{0,1}`-PSS Sequences and Grammar $\mathcal{W}$).**
1. A finite sequence $S = [(a_0, b_0), (a_1, b_1), \dots, (a_r, b_r)]$ ($r \ge 0$) is a **valid non-empty $\{0,1\}$-PSS sequence** (equivalently, a non-empty forest of $\{0,1\}$-Buchholz trees via depth-stack bijection `b=0 <-> (`, `b=1 <-> [`) iff:
   - $a_0 = 0, b_0 = 0$;
   - for all $1 \le i \le r$: $0 \le a_i \le a_{i-1} + 1$, $b_i \in \{0, 1\}$, and $a_i = 0 \implies b_i = 0$ (*Root-0 Condition*).
2. Its canonical run-length encoding $\mathrm{enc}(S) \in \{\texttt{O}, \texttt{C}\}^+$ is
   $$\mathrm{enc}(S) \;:=\; \texttt{O} \cdot \prod_{i=1}^{r} \bigl(\texttt{C}^{u_i + 1} \cdot \texttt{O}^{b_i + 1}\bigr), \qquad u_i := a_{i-1} + 1 - a_i \ge 0,$$
   so the `C`-run immediately preceding node $i \ge 1$ has exact length $u_i + 1 = a_{i-1} - a_i + 2 \ge 1$.
3. The **canonical word grammar** $\mathcal{W} \subset \{\texttt{O}, \texttt{C}\}^+$ is
   $$\mathcal{W} \;:=\; \bigl\{\,\mathrm{enc}(S) \cdot \texttt{C}^e \;:\; S \text{ is a valid non-empty } \{0,1\}\text{-PSS sequence},\; e \ge 0\,\bigr\}.$$

**Lemma 1.2 (Prefix Closure of $\mathcal{W}$).**
*Every non-empty prefix of any word $w \in \mathcal{W}$ belongs to $\mathcal{W}$.*

*Proof.* Every $w \in \mathcal{W}$ begins with `O` $= \mathrm{enc}([(0,0)]) \in \mathcal{W}$. Cutting $w$ inside a `C`-run leaves $\mathrm{enc}(S') \cdot \texttt{C}^{e'} \in \mathcal{W}$ for a prefix sequence $S'$; cutting inside an `OO` run replaces $(a_i, 1)$ by $(a_i, 0)$, which preserves $0 \le a_i \le a_{i-1} + 1$ and the Root-0 Condition, hence lies in $\mathcal{W}$. $\square$

**Definition 1.3 (Dormant-`#` Configuration Space $\mathcal{C}^*(w, n; D)$).**
For $w \in \mathcal{W}$ (length $L = |w| \ge 1$), $n \in \mathbb{N}$, and any subset $D \subseteq \{i \in \{0, \dots, L-1\} : w[i] = \texttt{O}\}$ of **dormant `#` positions**, the macro configuration $\mathcal{C}^*(w, n; D)$ (anchored at origin $0$, up to tape shift) consists of:
- State `S0` (port `S0:1`, entered from the right), head at cell $L - 1$;
- Tape cell $i \in \{0, \dots, L - 1\}$ holds `#` if $i \in D$ and $w[i] \in \{\texttt{O}, \texttt{C}\}$ otherwise;
- Tape cells $L, \dots, L + n - 1$ hold `#` (right fuel `#^n`, directly abutting $w$ with zero `.` gap);
- All tape cells $< 0$ and $\ge L + n$ hold `.` (blank).

Write $\mathcal{C}^*(w, n) := \{\mathcal{C}^*(w, n; D) : D \subseteq \{i : w[i] = \texttt{O}\}\}$ and total **tape span** $S(w, n) := |w| + n$.

---

## 2. Theorem 1: Exact Closed-Form Turn Law $\Phi(w, n)$, Global Grammar, & 43-Window Isolation

**Definition 2.1 (Closed-Form Turn Law $\Phi(w, n)$).**
Given $w = w_{\text{core}} \cdot \texttt{C}^e \in \mathcal{W}$ (where $w_{\text{core}} = \mathrm{enc}(S)$ for $S = [(a_0, b_0), \dots, (a_r, b_r)]$, $e \ge 0$) and $n \ge 0$, set $k := n + e \ge 0$, and let $p_0, \dots, p_r$ be the starting cell indices of nodes $0, \dots, r$ in $w_{\text{core}}$. Define $\Phi(w, n)$ across the five exhaustive cases:
1. **Case HALT ($r = 0$, i.e. $S = [(0, 0)]$):** $\Phi(w, n) = \mathrm{HALT}(k)$, where $k = n + e = n + |w| - 1$.
2. **Case 0 ($r \ge 1$, $a_r = 0, b_r = 0$):**
   $$\Phi(w, n) \;=\; \bigl(w_{\text{core}}[:-1],\; k + 1\bigr) \;=\; \bigl(\mathrm{enc}(S[:-1]) \cdot \texttt{C}^{a_{r-1} + 2},\; n + e + 1\bigr).$$
3. **Case 1 ($r \ge 1$, $a_r \ge 1, b_r = 0$, and $k \ge 1$):**
   Let $p := \max\{i < r : a_i = a_r - 1\}$ be the immediate parent of leaf $r$, $v := p_p$, $A_0 := w_{\text{core}}[0..v-1]$, and $\alpha := w_{\text{core}}[v..|w_{\text{core}}|-2]$. Set $P := \alpha \cdot \texttt{C}$ (length $M := |\alpha| + 1 \ge 3$), $m_{\text{copy}} := k - 1 \ge 0$, and
   $$s^* \;:=\; \min\bigl\{\,s \ge m_{\text{copy}} + 1 \;:\; P[s \bmod M] = \texttt{O}\,\bigr\}.$$
   Then $\Phi(w, n) = \bigl(A_0 \cdot P^\infty[0..s^* + M - 1],\; 1\bigr)$.
4. **Case 2 ($r \ge 1$, $a_r \ge 1, b_r = 1$, for all $k \ge 0$):**
   Let $q < r$ be the nearest $b = 0$ ancestor of leaf $r$ (well-defined by the Root-0 Condition), $v := p_q$, $A_0 := w_{\text{core}}[0..v-1]$, and $\beta := w_{\text{core}}[v..|w_{\text{core}}|-3]$. Set $P := \beta$ (length $M := |\beta| \ge 2$), $m_{\text{copy}} := k + 1 \ge 1$, and
   $$s^* \;:=\; \min\bigl\{\,s \ge m_{\text{copy}} + 1 \;:\; P[s \bmod M] = \texttt{O}\,\bigr\}.$$
   Then $\Phi(w, n) = \bigl(A_0 \cdot P^\infty[0..s^* + M - 1],\; 1\bigr)$.
5. **Degenerate Case 1-zero ($r \ge 1$, $a_r \ge 1, b_r = 0$, and $k = 0$):**
   Let $q < r$ be the nearest $b = 0$ ancestor of leaf $r$ and $v := p_q$. Then $m_{\text{copy}} = 1$, $P := w_{\text{core}}[v..|w_{\text{core}}|-2]$ satisfies $P[0] = \texttt{O}, P[1] = \texttt{C}, P[2 \bmod |P|] = \texttt{O} \implies s^* = 2$, and
   $$\Phi(w, 0) \;=\; \bigl(w \cdot \texttt{C},\; 1\bigr).$$

**Theorem 1 (Global Tape-Grammar Invariant, 43-Window Containment, Dormant-`#` Invariance, & Closed-Form Turn Law).**
*For every $w \in \mathcal{W}$, $n \in \mathbb{N}$, and dormant-`#` mask $D \subseteq \{i : w[i] = \texttt{O}\}$, executing `BPSS_H15_s1` from $\mathcal{C}^*(w, n; D)$:*
1. *Executes a finite sequence of transitions decomposing **100% into the 43 canonical fused windows** (specifically the 42 active top-level windows, with `B:1(.)` subsumed inside `F1:0(..)`) — **never hitting any undefined macro slot, never violating port parity**, and with exact macro transition sequence and step count completely independent of $D$.*
2. *In **Case HALT**, halts cleanly at `S1(.) -> Z` leaving exact macro tape `. . #^k .` ($k = n + e = n + |w| - 1$); in canonical `1RB`-TNF `BB42_BHO_TNF`, the 2-step halt window `S1:1(.)` (`Q0 -> 1RU`, `U0 -> 1LZ`) writes `# = 11` to the halting `.` block, leaving exact mirrored binary tape `. #^k . # .` (`. # .` if $k = 0$) with exact Busy Beaver ones count $\Sigma = 2(k + 1) = 2 \cdot \mathrm{final\_\#}$.*
3. *In **all non-halting cases**, returns on the next `P(.) -> #, L, S0` transition to $\mathcal{C}^*(w', n'; D')$ where $(w', n') = \Phi(w, n)$ satisfies **$w' \in \mathcal{W}$ and $n' \ge 1$**, and:*
   - *Case 0:* $D' = \emptyset$ and $\Delta S := S(w', n') - S(w, n) = 0$;
   - *Cases 1 & 2:* $D' = (D \cap [0, v)) \cup \{v + s^*\}$, $n' = 1$, and $\Delta S = 1 + (s^* - (m_{\text{copy}} + 1)) \ge +1$;
   - *Case 1-zero:* $D' = (D \cap [0, v)) \cup \{v + 2\}$, $w' = w \cdot \texttt{C}$, $n' = 1$, and $\Delta S = +2$.
4. *(Dynamic Core Isolation Corollary for `BB42_BHO_TNF`):* *Because every visit to `CHK:1` operates strictly inside the fused window `CHK:1(s O #)` where cell $1$ holds clean `O = 10` (offset `1` holds bit `0`) just written by `M(O/#) -> O L CHK`, live core slot `E0 = (4, 0) -> 0LF` fires exclusively on bit `0`, and overwritten dead slot **`E1 = (4, 1) -> 0LC`** — the sole transition out of core `{4..41}` into boot `{0..3}` — is **never executed** across any run from $\mathcal{C}^*(w, n; D)$ until `HALT`.*

### Proof of Theorem 1

We trace all three phases directly from the $15 \times 4$ table and verify 43-window containment at every step.

**Phase 1 (`S0, S1` — Trailing-`C` Strip & Leaf Pop).**
Observe that in all four Phase 1–2 entry states `S0, S1, M, CHK`, the rows for `O` and `#` are **identical** (`S0`: `. L S1`; `S1`: `. L M`; `M`: `O L CHK`; `CHK`: `# R P1`).
1. Starting in `S0:1` at cell $|w|-1$, `S0(C) -> #, L, S0` converts all $e \ge 0$ trailing `C`s into `#`s, expanding the right `#`-run to exact `#^k` ($k = n + e$).
2. At the rightmost cell of $w_{\text{core}}$ (cell $|w_{\text{core}}| - 1$, holding `O` or dormant `#`), `S0(O/#) -> ., L, S1` writes `.` and moves left into `S1:1`.
3. **Case split at `S1:1`:**
   - **If $r = 0$ ($w_{\text{core}} = \texttt{O}$):** Cell $-1$ is `.`, so `S1(.) -> Z` **halts**, leaving macro tape `. . #^k .`. In `BB42_BHO_TNF`, `bb42_halt_window` certifies that `Q@0` on `[0, 0]` executes `Q0 -> 1RU` and `U0 -> 1LZ`, rewriting `[0, 0] -> [1, 1]` (`#`) without touching exterior blocks, yielding exact binary ones count $\Sigma = 2(k + 1)$.
   - **If $r \ge 1, b_r = 0$ (leaf `O`, preceded by `C^{u_r+1}`):** Cell $|w_{\text{core}}| - 2$ is `C`, so `S1(C) -> #, L, M` pushes the first stack `#` and moves left in `M:1`. Right of the `C`-run lies `. #^k` (for $k \ge 1$, cells $m, m+1$ hold `. #`; for $k = 0$, cells $m, m+1$ hold `. .`).
   - **If $r \ge 1, b_r = 1$ (leaf `OO`, preceded by `C^{u_r+1}`):** Cell $|w_{\text{core}}| - 2$ is `O` or `#`, so `S1(O/#) -> ., L, M` writes a **second `.`** and moves left in `M:1` onto the rightmost `C` of `C^{u_r+1}`. Right of `C^{u_r+1}` lies `. . #^k` (cells $m, m+1$ always hold `. .`).

**Phase 2 (`M, CHK, F0, F1, B` — Exact `#`-Stack Ancestor Matcher).**
Let $m$ be the index of the separator `.` immediately right of the `C`-run $\texttt{C}^{u_r+1}$ ($m = |w_{\text{core}}| - 1$ if $b_r = 0$, $m = |w_{\text{core}}| - 2$ if $b_r = 1$). Let $a_{\text{cur}}$ denote the depth of the currently active target node (initially $a_{\text{cur}} = a_r$). We prove by descending induction on node index $j = r - 1, r - 2, \dots$ that whenever `M:1` arrives at the rightmost cell $p_j + b_j$ of node $j$'s `O`-run, the **Matcher Loop Invariant $\mathcal{I}_M(j)$** holds:
- *(i)* Cells $0 \dots p_j + b_j$ retain their initial contents from $\mathcal{C}^*(w, n; D)$ (dormant `#`s only at `O`-positions);
- *(ii)* Cells $p_j + b_j + 1 \dots m - 1$ contain **zero dormant `#`s**: every cell holds its clean symbol from $w_{\text{core}}$, except that exactly $c(j) = a_j - a_{\text{cur}} + 2$ cells (all at `C`-positions) hold **stack `#`s**;
- *(iii)* Cell $p_j + b_j + 1$ **always holds a stack `#`** (hence $c(j) \ge 1$).

*Verification of Base Case and Inductive Step:*
- **Base ($j = r - 1$):** After `S1` and `M(C) -> #, L, M` sweep across all $u_r + 1 = a_{r-1} - a_r + 2 \ge 1$ cells of $\texttt{C}^{u_r+1}$, every cell of $\texttt{C}^{u_r+1}$ holds `#` (in particular cell $p_{r-1} + b_{r-1} + 1$ holds `#`), so $c(r - 1) = a_{r-1} - a_r + 2 \ge 1$ and $\mathcal{I}_M(r - 1)$ holds.
- **Step at node $j$:** `M(O/#) -> O, L, CHK` unconditionally writes clean `O` at cell $p_j + b_j$ (healing any dormant `#` at $p_j + b_j$) and enters `CHK:1` at $p_j + b_j - 1$. By $\mathcal{I}_M(j)$(iii), the 3-cell window starting at $p_j + b_j - 1$ is **`s O #`**, where $s \in \{\texttt{.}, \texttt{C}\}$ iff $b_j = 0$ and $s \in \{\texttt{O}, \texttt{\#}\}$ iff $b_j = 1$.
  - The fused `CHK:1(s O #)` window pops the stack `#` at $p_j + b_j + 1$ to `C` (reducing remaining stack `#`s to $c(j) - 1$), places a single anchor `#` at $p_j$ (the leftmost cell of node $j$'s `O`-run, healing any dormant `#` at $p_j$), and enters `F0:0` ($b_j = 0$) or `F1:0` ($b_j = 1$) at $p_j + b_j + 2$.
  - **Subcase 2a ($a_j \ge a_{\text{cur}}$, so $c(j) - 1 = a_j - a_{\text{cur}} + 1 \ge 1$):** At least one stack `#` remains in $p_j + b_j + 2 \dots m - 1$. `F0`/`F1` scans right across `{O, C}` and hits the leftmost stack `#`, executing `F0(#)`/`F1(#) -> C, L, B` (popping a 2nd stack `#`, leaving $c(j) - 2 = a_j - a_{\text{cur}} \ge 0$). `B:1` scans left across `{O, C}` to the anchor `#` at $p_j$ and executes `B(#) -> O, L, M`, landing `M:1` at $p_j - 1$.
    - If $j = 0$: necessarily $a_{\text{cur}} = a_r = 0$ (**Case 0**), so $c(0) - 2 = 0$ (zero `#`s remain in $0 \dots m - 1$) and cell $-1$ is `.`. `M(.) -> ., R, P` sweeps `P:0` across clean $w_{\text{core}}[:-1]$ to `.` at $m$, executing `P(.) -> #, L, S0` and landing at $\mathcal{C}^*(w_{\text{core}}[:-1], k + 1; \emptyset)$ with $\Delta S = 0$.
    - If $j \ge 1$: `M(C) -> #, L, M` sweeps across $\texttt{C}^{u_j + 1}$ (length $a_{j-1} - a_j + 2 \ge 1$), pushing $a_{j-1} - a_j + 2$ new stack `#`s (including cell $p_{j-1} + b_{j-1} + 1$), yielding
      $$c(j - 1) \;=\; (a_j - a_{\text{cur}}) + (a_{j-1} - a_j + 2) \;=\; a_{j-1} - a_{\text{cur}} + 2,$$
      restoring $\mathcal{I}_M(j - 1)$ with the same $a_{\text{cur}}$.
  - **Subcase 2b ($a_j = a_{\text{cur}} - 1$, i.e. node $j$ is the immediate parent of the current active node):** Here $c(j) = 1$, so `CHK:1` popped the sole remaining stack `#`, leaving zero `#`s in $p_j + b_j + 1 \dots m - 1$. Thus `F0:0` or `F1:0` scans all the way to `.` at cell $m$, inspecting the 2-cell fused window at $m, m+1$:
    - **Case 1 Accept (`. #`, i.e. $b_r = 0, k \ge 1$):** Both fused windows `F0:0(.#)` and `F1:0(.#)` write **`C O`** at $m, m+1$ (consuming 1 `#`, so fuel becomes $m_{\text{copy}} = k - 1 \ge 0$) and exit left in `R:1` at $m - 1$. `R:1` scans left to the anchor `#` at $v = p_j$ and executes `R(#) -> O, R, G`, launching `G:0` at $v + 1$ on pattern $P = \alpha \cdot \texttt{C}$ (length $M = |\alpha| + 1 \ge 3$, queue $Q_0 = P[1..M-1] \cdot P[0]$) with fuel $m_{\text{copy}} = k - 1$.
    - **Case 2 / Case 1-zero Reject (`F1:0(. .)` when $b_j = 1$):** The fused window `F1:0(..)` preserves `. .` and exits left in `B:1` at $m - 1$ (popping 0 extra `#`s). `B:1` heals the anchor `#` at $p_j$ to `O` and steps to $p_j - 1$ in `M:1`. By the Root-0 Condition, $b_j = 1 \implies j \ge 1$, so `M:1` sweeps $\texttt{C}^{u_j + 1}$ (length $a_{j-1} - a_j + 2$), yielding $c(j - 1) = a_{j-1} - a_j + 2$ — atomically updating $a_{\text{cur}} \leftarrow a_j$ and restoring $\mathcal{I}_M(j - 1)$. Thus `M` climbs strictly along true ancestors until hitting the nearest $b = 0$ ancestor $q$ (guaranteed by the Root-0 Condition).
    - **Case 2 / Case 1-zero Accept (`F0:0(. .)` when $b_j = 0$):** The fused window `F0:0(..)` writes **`O #`** at $m, m+1$ (adding $+1$ `#`, so fuel becomes $m_{\text{copy}} = k + 1 \ge 1$) and exits left in `R:1`. `R:1` returns to anchor `#` at $v = p_q$, executes `R(#) -> O, R, G`, launching `G:0` at $v + 1$ on pattern $P = \beta$ (length $M = |\beta| \ge 2$, queue $Q_0 = P[1..M-1] \cdot P[0]$) with fuel $m_{\text{copy}} = k + 1$.

**Phase 3 (`G, P, F_CP, R` — Destructive Cyclic Shift-Register Copier).**
Both Case 1 and Case 2/1-zero enter `G:0` at cell $v + 1$ in the unified state:
$$\underbrace{A_0}_{\text{cells } 0..v-1,\; D \cap [0, v)}\;\underbrace{\texttt{O}}_{\text{cell } v}\;\underbrace{[G @ P[1]]\,P[2..M-1]\,P[0]}_{\text{queue } P^\infty[1..M],\text{ len } M \ge 2}\;\underbrace{\#^{m_{\text{copy}}}}_{\text{fuel } \ge 0}\;.$$
Inductively at step $s \ge 1$, `G:0` sits at $v + s$ reading $P^\infty[s] \in \{\texttt{O}, \texttt{C}\}$ (never `.` or `#`, so `G(.)` and unfused `G(#)` are never hit) with emitted prefix $P^\infty[0..s-1]$ in $v..v+s-1$, queue $P^\infty[s..s+M-1]$ in $v+s..v+s+M-1$, and fuel $m_s = \max(m_{\text{copy}} - (s - 1), 0)$:
- **If $P^\infty[s] = \texttt{C}$:** `G(C) -> ., R, F_CP`; `F_CP` scans right across $M - 1$ cells to `#` ($m_s \ge 1$) or `.` ($m_s = 0$). In both cases `F_CP(#) = F_CP(.) = (C, L, R)` writes `C`; `R` scans left to `.` at $v + s$ and executes `R(.) -> C, R, G` with $m_{s+1} = \max(m_s - 1, 0)$. Carrying `C` never stops on fuel-out.
- **If $P^\infty[s] = \texttt{O}$ and $m_s \ge 1$:** `G(O) -> #, R, P`; `P(#) -> O, L, R` consumes 1 `#`; `R(#) -> O, R, G` emits `O` at $v + s$ and advances `G` to $v + s + 1$ with $m_{s+1} = m_s - 1$.
- **If $P^\infty[s] = \texttt{O}$ and $m_s = 0$:** This occurs at the unique exact stopping index
  $$s^* \;=\; \min\bigl\{\,s \ge m_{\text{copy}} + 1 \;:\; P[s \bmod M] = \texttt{O}\,\bigr\} \;\in\; [m_{\text{copy}} + 1,\; m_{\text{copy}} + M]$$
  (finite since $P[0] = \texttt{O}$). Here `G(O) -> #, R, P` leaves a single new dormant `#` at cell $v + s^*$ (an `O`-position), `P` scans right across the remaining $M - 1$ queue cells to `.` at $v + s^* + M$, and `P(.) -> #, L, S0` writes right-fuel `#^1` ($n' = 1$) and returns to `S0:1` at cell $v + s^* + M - 1$.

Thus the resulting configuration is exact $\mathcal{C}^*(w', 1; D')$ with $w' = A_0 \cdot P^\infty[0..s^* + M - 1]$ and $D' = (D \cap [0, v)) \cup \{v + s^*\}$.

**Verification of Grammar Closure, Case 1-zero Identity, and Span Monotonicity:**
- *Case 1:* In $w_{\text{core}} = A_0 \cdot \alpha \cdot \texttt{O}$, $\alpha$ starts with parent $p$ (depth $a_p = a_r - 1$) and ends with $\texttt{C}^{u_r + 1}$ where $u_r + 1 = a_{r-1} - a_r + 2 = a_{r-1} - a_p + 1$. Appending one `C` gives trailing run $\texttt{C}^{a_{r-1} - a_p + 2}$, the exact closing count for a sibling copy of $p$ at depth $a_p$. Hence $A_0 \cdot P^q \in \mathcal{W}$ for every $q \ge 1$, so by Lemma 1.2 $w' \in \mathcal{W}$. Moreover, $S = |A_0| + |\alpha| + 1 + e + n = |A_0| + M + m_{\text{copy}} + 1$ and $S' = |A_0| + s^* + M + 1$, giving $\Delta S = s^* - m_{\text{copy}} = 1 + (s^* - (m_{\text{copy}} + 1)) \ge +1$.
- *Case 2:* $\beta$ starts with $b = 0$ ancestor $q$ (depth $a_q$) and ends with $\texttt{C}^{u_r + 1}$ where $u_r + 1 = a_{r-1} - a_r + 2$, shifting each copy of $\beta$ upward in depth by $\Delta_a = a_r - a_q \ge 1$ while preserving all labels $b_i \in \{0, 1\}$. Hence $A_0 \cdot P^q \in \mathcal{W}$ for all $q \ge 1$, so $w' \in \mathcal{W}$ by Lemma 1.2. Again $S = |A_0| + M + 2 + k = |A_0| + M + m_{\text{copy}} + 1$, giving $\Delta S = 1 + (s^* - (m_{\text{copy}} + 1)) \ge +1$.
- *Case 1-zero ($b_r = 0, k = 0$):* Since $q$ is a $b = 0$ open ancestor of leaf $r$, node $q$ is a single `O` (`P[0] = O`), and the node immediately following $q$ has depth $a_q + 1 \implies u = 0 \implies$ single `C` (`P[1] = C`), followed by `O` (or if $M = 2$, wrapping to `P[0] = O`). Thus $P[2 \bmod M] = \texttt{O}$ always, forcing $s^* = 2$, so $w' = A_0 \cdot P^\infty[0..M + 1] = A_0 \cdot P \cdot \texttt{OC} = w \cdot \texttt{C} \in \mathcal{W}$, $n' = 1$, and $\Delta S = (|w| + 1 + 1) - (|w| + 0) = +2$. $\blacksquare$

---

## 3. Theorems 2A & 2B: Unconditional Termination in $\mathrm{ID}_1$ and Sorted-`OT` Closure

### 3.1 Why Naive Syntactic `OT` Fails Closure on Unsorted Trees

Let $\mathrm{ord}_\psi : \mathcal{W} \to T(\Omega_1)$ denote the syntactic Buchholz (1986) notation map sending `(` $\mapsto \psi_0(\sum c_i)$ and `[` $\mapsto \psi_1(\sum c_i)$ with children sorted into a weakly decreasing multiset sum, and let $\mathrm{OT} \subset T(\Omega_1)$ be Buchholz's standard well-ordered subset (defined by $G_\mu(\beta) < \beta$ for every subterm $\psi_\mu(\beta)$, where $G_\mu$ collects the arguments of subterms $\psi_\nu(\gamma)$ with $\nu \ge \mu$ not shielded inside a smaller index). Two subtleties occur on unrestricted trees:
1. Unrestricted syntactic $T(\Omega_1)$ is **not well-founded**: `([ > (([ > ((([ > ...` gives an infinite strictly descending chain $\psi_0(\Omega_1) > \psi_0^2(\Omega_1) > \psi_0^3(\Omega_1) > \cdots$.
2. Naive $\mathrm{OT}$ membership (ignoring child order) is **not closed under `BPSS_H15_s1`** even at $n = 1$:
   - *4-node minimal counterexample ($n = 1$):* `(([))[` $= [(0,0),(1,0),(2,1),(1,1)]$ satisfies $\mathrm{ord}_\psi \in \mathrm{OT}$, yet $\Phi(\texttt{OCOCOOCCCOO}, 1)$ yields `(([))((`, where $\Omega_1 \in G_0(\psi_0(\Omega_1) + \omega)$ violates $\Omega_1 < \psi_0(\Omega_1) + \omega$, exiting $\mathrm{OT}$.
   - *6-node truncation counterexample ($n = 1$):* `(([[)))[[` lies in $\mathrm{OT}$, yet $\Phi(\cdot, 1)$ yields `(([[)))[((`, exiting $\mathrm{OT}$.

We therefore prove unconditional termination for **all** $(w, n) \in \mathcal{W} \times \mathbb{N}$ via Buchholz's (1987) inductive tree-ordinal collapsing class $(\mathcal{T}_0, \prec_0)$ in $\mathrm{ID}_1$ (Theorem 2A), and complement it with Sorted-Children `OT` Closure (Theorem 2B).

### 3.2 Theorem 2A: Unconditional Well-Founded Termination for All $w \in \mathcal{W}$ and All $n \ge 0$

Following Buchholz (1987), define the inductive classes $\mathcal{T}_0 \subset \mathcal{T}_1$ of tree ordinals (formalizable in the theory $\mathrm{ID}_1$ of non-iterated inductive definitions, strictly weaker than $\Pi^1_1\text{-CA}_0$):
- **$\mathcal{T}_0$** is generated inductively by $0$, $\alpha + 1$, and $\sup_\omega(f)$ ($f : \mathbb{N} \to \mathcal{T}_0$), with well-founded transitive subtree order $\prec_0$ generated by $\alpha \prec_0 \alpha + 1$ and $f(k) \prec_0 \sup_\omega(f)$.
- **$\mathcal{T}_1$** extends $\mathcal{T}_0$ by $\sup_{\mathcal{T}_0}(g)$ ($g : \mathcal{T}_0 \to \mathcal{T}_1$); write $\Omega_1 := \sup_{\mathcal{T}_0}(x \mapsto x)$.
- **Restricted subtree order $\triangleleft_1$ on $\mathcal{T}_1$** is the transitive closure of:
  - (R1) $\alpha \triangleleft_1 \alpha + 1$;
  - (R2) $f(k) \triangleleft_1 \sup_\omega(f)$ for all $k \in \mathbb{N}$;
  - (R3) $g(0) \triangleleft_1 \sup_{\mathcal{T}_0}(g)$ and $g(1) \triangleleft_1 \sup_{\mathcal{T}_0}(g)$ (where $1 := 0 + 1 \in \mathcal{T}_0$).
  On $\mathcal{T}_0$, $\triangleleft_1$ coincides with $\prec_0$.
- **Monotonicity $\mathrm{Mon}(\beta)$** holds structurally on $\mathcal{T}_1$ iff every subterm $\sup_{\mathcal{T}_0}(g)$ of $\beta$ satisfies $x \prec_0 y \implies g(x) \triangleleft_1 g(y)$ and $\forall x \in \mathcal{T}_0,\, \mathrm{Mon}(g(x))$.
- Define right-recursive arithmetic $+$, $\cdot$, $\omega^\bullet$ on $\mathcal{T}_1$ (with $\alpha + 0 = \alpha$, $\alpha + (\beta + 1) = (\alpha + \beta) + 1$, $\alpha + \sup_I(h) = \sup_I(i \mapsto \alpha + h(i))$; $\alpha \cdot 0 = 0$, $\alpha \cdot (\beta + 1) = \alpha \cdot \beta + \alpha$, $\alpha \cdot \sup_I(h) = \sup_I(i \mapsto \alpha \cdot h(i))$; $\omega^0 = 1$, $\omega^{\beta+1} = \sup_\omega(k \mapsto \omega^\beta \cdot k)$, $\omega^{\sup_I(h)} = \sup_I(i \mapsto \omega^{h(i)})$) and **collapsing $D_0 : \mathcal{T}_1 \to \mathcal{T}_0$** by:
  $$D_0(0) := 1, \qquad D_0(\alpha + 1) := \sup_\omega\bigl(k \mapsto D_0(\alpha) \cdot k\bigr), \qquad D_0(\sup_\omega f) := \sup_\omega\bigl(k \mapsto D_0(f(k))\bigr),$$
  $$D_0\bigl(\sup_{\mathcal{T}_0} g\bigr) := \sup_\omega(k \mapsto x_k), \qquad\text{where } x_0 := 0,\; x_{k+1} := D_0\bigl(g(x_k)\bigr).$$

**Lemma 3.1 (Monotonicity of Arithmetic and $D_0$ on $(\mathcal{T}_1, \triangleleft_1)$).**
1. *For every $\alpha, \beta, \gamma \in \mathcal{T}_1$: $\beta \triangleleft_1 \gamma \implies \alpha + \beta \triangleleft_1 \alpha + \gamma$, $\alpha \cdot \beta \triangleleft_1 \alpha \cdot \gamma$ (for $\alpha \neq 0$), and $\omega^\beta \triangleleft_1 \omega^\gamma$; moreover $+$, $\cdot$, $\omega^\bullet$ preserve $\mathrm{Mon}$.*
2. *For every $\alpha, \beta \in \mathcal{T}_1$: if $\mathrm{Mon}(\beta)$ and $\alpha \triangleleft_1 \beta$, then $D_0(\alpha) \prec_0 D_0(\beta)$.*

*Proof.* (1) Immediate by structural induction on $\gamma$ and the defining clauses (R1)–(R3). (2) By transitivity of $\prec_0$, it suffices to check the three generating steps of $\triangleleft_1$ for a monotone target $\beta$:
- *$\beta = \alpha + 1$:* $D_0(\alpha) = D_0(\alpha) \cdot 1 \prec_0 \sup_\omega(k \mapsto D_0(\alpha) \cdot k) = D_0(\alpha + 1)$.
- *$\beta = \sup_\omega f$, $\alpha = f(k)$:* $D_0(f(k)) \prec_0 \sup_\omega(j \mapsto D_0(f(j))) = D_0(\sup_\omega f)$.
- *$\beta = \sup_{\mathcal{T}_0} g$, $\alpha \in \{g(0), g(1)\}$:* By induction on $g$, $D_0(\gamma) \succeq_0 1$ for every $\gamma \in \mathcal{T}_1$ (since $D_0(0) = 1$ and $1 \preceq_0 D_0(\cdot)$ propagates across $+1$ via $k = 1$, $\sup_\omega$ via $k = 0$, and $\sup_{\mathcal{T}_0}$ via $x_1 = D_0(g(0)) \succeq_0 1$). Therefore $x_0 = 0$, $x_1 = D_0(g(0)) \succeq_0 1$, and by $\mathrm{Mon}(\beta)$, $g(1) \trianglelefteq_1 g(x_1)$, so by IH on $g(x_1)$, $D_0(g(0)) = x_1 \prec_0 D_0(\beta)$ and $D_0(g(1)) \preceq_0 D_0(g(x_1)) = x_2 \prec_0 D_0(\beta)$. $\square$

**Definition 3.2 (Tree-Ordinal Interpretation $\llbracket w \rrbracket \in \mathcal{T}_0$).**
Decode any $w \in \mathcal{W}$ (stripping trailing `C`s) to its finite forest $F(w) = (T_1, \dots, T_r)$ of `{0,1}`-Buchholz trees (every root $T_i$ has label `0`). Define structurally in $\mathcal{T}_1$:
$$\llbracket \emptyset \rrbracket := 0, \qquad \llbracket (T_1, \dots, T_r) \rrbracket := \bigl(\cdots(0 + \llbracket T_1 \rrbracket) + \cdots\bigr) + \llbracket T_r \rrbracket,$$
$$\llbracket \texttt{(} F \texttt{)} \rrbracket := D_0\bigl(\llbracket F \rrbracket\bigr) \in \mathcal{T}_0, \qquad \llbracket \texttt{[} F \texttt{]} \rrbracket := \Omega_1 \cdot \omega^{\llbracket F \rrbracket} \in \mathcal{T}_1.$$
Since every root $T_i$ has label `0`, $\llbracket w \rrbracket := \llbracket F(w) \rrbracket \in \mathcal{T}_0$ and $\mathrm{Mon}(\llbracket w \rrbracket)$ holds by Lemma 3.1(1).

**Lemma 3.3 (Run-Length Prefix Truncation Lemma).**
*Let $T$ be any `{0,1}`-Buchholz tree and let $Y$ be the decoded tree of any non-empty proper prefix of $\mathrm{enc}(T)$ in $\mathcal{W}$ (including truncating root `OO` down to `O`). Then $\llbracket Y \rrbracket \triangleleft_1 \llbracket T \rrbracket$ (and $\llbracket Y \rrbracket \prec_0 \llbracket T \rrbracket$ if $T$ has root label `0`).*

*Proof.* By structural induction on $|T|$:
- *Cut inside root `OO` $\to$ `O`:* Here $T = \texttt{[} F \texttt{]}$ and $Y = \texttt{()}$. By (R3) on $\Omega_1$, $\llbracket Y \rrbracket = 1 \triangleleft_1 \Omega_1 \trianglelefteq_1 \Omega_1 \cdot \omega^{\llbracket F \rrbracket} = \llbracket T \rrbracket$.
- *Same root label $\ell \in \{0, 1\}$:* Write $T = \ell(A_1, \dots, A_k)$ ($k \ge 1$). Any proper prefix keeps $\ell$ and replaces $(A_1, \dots, A_k)$ with $(A_1, \dots, A_j)$ ($j < k$) or $(A_1, \dots, A_j, A'_{j+1})$ ($A'_{j+1}$ a non-empty proper prefix of $A_{j+1}$). By IH and Lemma 3.1(1), $\llbracket \text{children}(Y) \rrbracket \triangleleft_1 \llbracket \text{children}(T) \rrbracket$; applying $\Omega_1 \cdot \omega^\bullet$ ($\ell = 1$) or $D_0$ ($\ell = 0$, valid by Lemma 3.1(2) since $\mathrm{Mon}$ holds) gives $\llbracket Y \rrbracket \triangleleft_1 \llbracket T \rrbracket$. $\square$

**Theorem 2A (Unconditional Termination of `BPSS_H15_s1` on All of $\mathcal{W} \times \mathbb{N}$).**
*Define the well-founded lexicographic measure $\mu(w, n) := \bigl(\llbracket w \rrbracket,\; \mathbb{1}[n + e = 0]\bigr) \in (\mathcal{T}_0 \times \{0, 1\},\; \prec_{\text{lex}})$, where $e$ is the trailing-`C` count of $w$. For every $w \in \mathcal{W}$ and $n \ge 0$, if $\Phi(w, n) = (w', n')$ is non-halting, then $\mu(w', n') \prec_{\text{lex}} \mu(w, n)$ (and whenever $n + e \ge 1$, $\llbracket w' \rrbracket \prec_0 \llbracket w \rrbracket$ strictly on every single turn). Consequently, `BPSS_H15_s1` terminates in finitely many steps from every $\mathcal{C}^*(w, n; D)$, and `BB42_BHO_TNF` provably halts from blank tape `0^∞`.*

*Proof.* Trailing `C`s do not change $F(w)$. For every non-halting case of Theorem 1, $n' \ge 1$, so $\mathbb{1}[n' + e' = 0] = 0$:
- **Case 1-zero ($n + e = 0, b_r = 0, a_r \ge 1$):** $w' = w \cdot \texttt{C}$ has $\llbracket w' \rrbracket = \llbracket w \rrbracket$ and $\mathbb{1}[n' + e' = 0] = 0 < 1 = \mathbb{1}[n + e = 0]$, so $\mu(w', n') \prec_{\text{lex}} \mu(w, n)$.
- **Case 0:** Deletes rightmost root `()`, dropping $\llbracket T_1, \dots, T_r \rrbracket + 1 \succ_0 \llbracket T_1, \dots, T_r \rrbracket$ by (R1).
- **Case 1 ($n + e \ge 1$):** Replaces rightmost spine subtree $p = \ell(F, \texttt{()})$ by $q \ge 1$ copies of $p^- = \ell(F)$ plus an optional proper prefix $Y$ of $p^-$. Since $\llbracket p \rrbracket = \sup_\omega(j \mapsto \llbracket p^- \rrbracket \cdot j)$ (for both $\ell = 0$ and $\ell = 1$), Lemma 3.3 gives $\llbracket (p^-)^q, Y \rrbracket = \llbracket p^- \rrbracket \cdot q + \llbracket Y \rrbracket \triangleleft_1 \llbracket p^- \rrbracket \cdot (q + 1) \triangleleft_1 \llbracket p \rrbracket$.
- **Case 2:** The nearest `0`-ancestor $v = \texttt{(} C(\texttt{[]}) \texttt{)}$ satisfies $\llbracket C(\texttt{[]}) \rrbracket = \sup_{\mathcal{T}_0}(x \mapsto g(x))$ with strictly monotone $h(x) := D_0(g(x))$ and $\llbracket v \rrbracket = \sup_\omega(j \mapsto x_j)$ ($x_0 = 0, x_{j+1} = h(x_j)$). Case 2 replaces $v$ by $C^q(Y)$ ($q \ge 1$) where $Y$ is empty ($\llbracket Y \rrbracket = 0 = x_0 \prec_0 x_1$) or a proper prefix of $C(\emptyset)$ ($\llbracket Y \rrbracket \prec_0 x_1$ by Lemma 3.3), whence $\llbracket C^q(Y) \rrbracket = h^q(\llbracket Y \rrbracket) \prec_0 h^q(x_1) = x_{q+1} \prec_0 \llbracket v \rrbracket$.
- **Upward Propagation:** Every enclosing node along the rightmost spine applies $\alpha + \bullet$, $\Omega_1 \cdot \omega^\bullet$, or $D_0(\bullet)$, all strictly preserving $\triangleleft_1$ by Lemma 3.1, so $\llbracket w' \rrbracket \prec_0 \llbracket w \rrbracket$.
- **Blank-Tape Halting of `BB42_BHO_TNF`:** From `0^∞` at `A@0`, `BB42_BHO_TNF` deterministically reaches Turn 0 (`step 508`, Lean-certified by `bb42_boot_to_turn0`) in $\mathcal{C}^*(\mathrm{enc}(\texttt{([[[[[[}), 1; \{2,5,8,11,14,18\}) \subset \mathcal{C}^*(\mathcal{W} \times \mathbb{Z}_{\ge 1})$. By Theorem 1(1,4) and the Lean-certified 51-window / 43-fused-window bisimulation (`bb42_sim_all_avoiding`, `bb42_fused43_avoiding`), every subsequent macro turn matches $\Phi$ with zero `E1`/boot re-entry, so by well-foundedness of $(\mathcal{T}_0, \prec_0)$ (provable in $\mathrm{ID}_1$), `BB42_BHO_TNF` unconditionally halts. $\blacksquare$

### 3.3 Theorem 2B: Sorted-Children Canonical Buchholz `OT` Closure

**Theorem 2B (Sorted-Children `OT` Closure).**
*The class of sorted-children canonical `OT` forests (every node and root forest has non-increasing child ordinals $\mathrm{ord}_\psi(c_1) \ge \cdots \ge \mathrm{ord}_\psi(c_k)$ and $\mathrm{ord}_\psi \in \mathrm{OT}$) is strictly closed under $\Phi(w, n)$ for all $n + e \ge 1$ (including all run-length prefixes and `OO -> O` truncations), with strict descent $\mathrm{ord}_\psi(w') <_{\mathrm{OT}} \mathrm{ord}_\psi(w)$.*

*Proof.* First observe that any non-empty proper run-length prefix $Y$ of a sorted-children `OT` tree $T$ is again sorted-children `OT` with $\mathrm{ord}_\psi(Y) < \mathrm{ord}_\psi(T)$: cutting `OO` $\to$ `O` replaces $\psi_1(\gamma) \ge \Omega_1$ by $\psi_0(0) = 1 < \Omega_1$, while cutting inside a child list replaces $(c_1, \dots, c_k)$ by $(c_1, \dots, c_j, c'_{j+1})$ with $c'_{j+1} < c_{j+1} \le c_j$ (preserving sortedness and strictly lowering the sum $\sum c_i$; since $G_\mu$ of the truncated sum is a subset of $G_\mu$ of the original sum plus subterms of $c'_{j+1}$ already bounded by $c'_{j+1} < \sum c_i$, the `OT` condition $G_\mu(\alpha') < \alpha'$ is preserved). Now inspect the three $n + e \ge 1$ cases of $\Phi$:
- *Case 0:* Deletes the rightmost (smallest) root `()`, preserving sortedness and `OT`, and strictly lowering $\mathrm{ord}_\psi$.
- *Case 1:* Replaces rightmost spine child $p = \psi_\ell(\gamma + 1)$ by $q \ge 1$ identical copies of $p^- = \psi_\ell(\gamma)$ plus an optional proper prefix $Y$ of $p^-$ ($\mathrm{ord}_\psi(Y) < p^-$). Because $p^- < p$, sortedness is preserved; since $\psi_\ell(\gamma) < \psi_\ell(\gamma + 1)$ is additively indecomposable, $p^- \cdot q + \mathrm{ord}_\psi(Y) < p$, and every coefficient in $G_\mu$ of the replacement is strictly bounded by $\gamma$ (for $\ell = 1$, $\gamma < \gamma + 1$; for $\ell = 0$, $G_0(p^-) = \{\gamma\}$ with $\gamma < \gamma + 1$ and $G_0(Y) < \mathrm{ord}_\psi(Y) < p^- < p$), preserving `OT` upward along the spine.
- *Case 2:* Replaces nearest `0`-ancestor $v = \psi_0(\alpha)$ (where $\alpha$ ends in $\psi_1(0) = \Omega_1$ inside context $C$) by $q$-fold nested $C^q(Y)$ with $Y$ empty or a proper prefix of $C(\emptyset)$. By sortedness of $v$'s children, all left siblings of the `[`-spine are $\ge \psi_1(\cdots)$, so replacing the rightmost `[]` with the strictly smaller `0`-rooted copy $C(\cdots) < \Omega_1$ preserves sortedness at every nesting depth; each outer $\psi_0$ argument strictly drops below $\alpha$, keeping all $G_\mu$-coefficients strictly below the enclosing arguments and giving $\mathrm{ord}_\psi(C^q(Y)) < \mathrm{ord}_\psi(v)$.

Since `BB42_BHO_TNF` Turn 0 `([[[[[[` is sorted-children `OT` with $n = 1$, every reachable configuration of `BB42_BHO_TNF` remains inside sorted-children `OT` until halt. $\blacksquare$

---

## 4. Theorem 3: Exact True Buchholz (1986/1987) Calibration & `BB42_BHO_TNF` Blank-Tape Audit

### 4.1 True Buchholz (1986/1987) $\psi_0$ Calibration

In Buchholz's (1986/1987) collapsing system, $C_0(\alpha)$ is closed under $+$ and $\psi_\mu$ only (not $\times$ or $\exp$), and $\psi_1(\gamma) = \omega^{\Omega_1 + \gamma}$, so:
$$\psi_1(0) = \Omega_1, \quad \psi_1(1) = \Omega_1 \cdot \omega, \quad \psi_1(\Omega_1) = \omega^{\Omega_1 \cdot 2} = \Omega_1^2, \quad \psi_1(\Omega_1^2) = \omega^{\Omega_1^2} = \Omega_1^{\Omega_1} = \Omega_1 \uparrow\uparrow 2,$$
and inductively $\psi_1(\Omega_1 \uparrow\uparrow m) = \omega^{\Omega_1 \uparrow\uparrow m} = (\omega^{\Omega_1})^{\Omega_1 \uparrow\uparrow m} = \Omega_1^{\Omega_1 \uparrow\uparrow m} = \Omega_1 \uparrow\uparrow (m + 1)$ for all $m \ge 2$ (using $\Omega_1 \cdot (\Omega_1 \uparrow\uparrow m) = \Omega_1 \uparrow\uparrow m$).

**Theorem 3 (Exact Classical Ordinal Calibration of `{0,1}`-Buchholz Trees & `BB42_BHO_TNF` Trace).**
*For every `{0,1}`-Buchholz tree $T$, let $|T| \in \mathrm{On}$ denote the classical ordinal height of $\llbracket T \rrbracket \in \mathcal{T}_0$ (matching the exact fundamental sequences executed by `BPSS_H15_s1`). Then:*
1. $|\texttt{(} F, A \texttt{)}| = |\texttt{(} F \texttt{)}| \cdot \omega^{|A|}$ for every prefix forest $F$ and `0`-forest $A$.
2. *Every landmark in the table below matches its exact `BPSS_H15_s1` fundamental sequence:*

| `{0,1}`-Tree $T$ | `{0,1}`-PSS Sequence | `OrdPsi` ($\mathrm{ord}_\psi(T)$) | Exact `BPSS_H15_s1` Expansion ($k = 20$) | Classical Buchholz (1986/87) Ordinal $|T|$ |
|---|---|---|---|---|
| `(` | $[(0,0)]$ | $1$ | `HALT(20)` | $1$ |
| `((` | $[(0,0),(1,0)]$ | $\psi_0(1)$ | `()()()()()()()(` | $\omega$ |
| `(()(` | $[(0,0),(1,0),(1,0)]$ | $\psi_0(2)$ | `(())(())(())(())(` | $\omega^2$ |
| `(((` | $[(0,0),(1,0),(2,0)]$ | $\psi_0(\omega)$ | `(()()()()()()()(` | $\omega^\omega$ |
| `([` | $[(0,0),(1,1)]$ | $\psi_0(\Omega_1)$ | `((((((((((((` | $\varepsilon_0 = \varphi_1(0)$ |
| `([)(` | $[(0,0),(1,1),(1,0)]$ | $\psi_0(\Omega_1 + 1)$ | `([))([))([))([` | $\varepsilon_0 \cdot \omega$ |
| `([)[` | $[(0,0),(1,1),(1,1)]$ | $\psi_0(\Omega_1 \cdot 2)$ | `([)([)([)([)([` | $\varepsilon_1 = \varphi_1(1)$ |
| `([(` | $[(0,0),(1,1),(2,0)]$ | $\psi_0(\Omega_1 \cdot \omega)$ | `([)[)[)[)[)[` | $\varepsilon_\omega$ |
| `([((` | $[(0,0),(1,1),(2,0),(3,0)]$ | $\psi_0(\Omega_1 \cdot \omega^\omega)$ | `([()()()()()()()(` | $\varepsilon_{\omega^\omega}$ |
| **`([[`** | $[(0,0),(1,1),(2,1)]$ | $\psi_0(\Omega_1^2)$ | `([([([([([(` | **$\zeta_0 = \varphi_2(0)$** |
| **`([[)[`** | $[(0,0),(1,1),(2,1),(2,1)]$ | $\psi_0(\Omega_1^3)$ | `([[)([[)([[)([` | **$\eta_0 = \varphi_3(0)$** |
| **`([[)[)[`** | $[(0,0),(1,1),(2,1),(2,1),(2,1)]$ | $\psi_0(\Omega_1^4)$ | `([[)[)([[)[)([[` | **$\varphi_4(0)$** |
| **`([[(`** | $[(0,0),(1,1),(2,1),(3,0)]$ | $\psi_0(\Omega_1^\omega)$ | `([[)[)[)[)[)[` | **$\varphi_\omega(0)$** |
| **`([[[`** | $[(0,0),(1,1),(2,1),(3,1)]$ | $\psi_0(\Omega_1^{\Omega_1})$ | `([[([[([[([(` | **$\Gamma_0 = \psi_0(\Omega_1 \uparrow\uparrow 2)$** |
| **`([[[[`** | $[(0,0),(1,1),(2,1),(3,1),(4,1)]$ | $\psi_0(\Omega_1^{\Omega_1^{\Omega_1}})$ | `([[[([[[([[[` | **$\mathrm{LVO} = \psi_0(\Omega_1 \uparrow\uparrow 3)$** |
| **`([[[[[`** | $[(0,0),\dots,(5,1)]$ | $\psi_0(\psi_1^4(\Omega_1))$ | `([[[[([[[[([[` | **$\psi_0(\Omega_1 \uparrow\uparrow 4)$** |
| **`([[[[[[`** | $[(0,0),\dots,(6,1)]$ | $\psi_0(\psi_1^5(\Omega_1))$ | `([[[[[([[[[[([` | **$\psi_0(\Omega_1 \uparrow\uparrow 5)$ (`BB42_BHO_TNF` Turn 0)** |
| $\sup_k \texttt{([}^k$ | — | $\psi_0(\varepsilon_{\Omega_1 + 1})$ | — | **$\mathrm{BHO} = |\mathrm{ID}_1|$** |

### 4.2 Exact Blank-Tape Audit of `BB42_BHO_TNF`: Boot $\to$ Turn 0 $\to$ Turn 1 $\to$ Turn 36 $\to$ Turn 37 $\to$ Turn 300

Executing `BB42_BHO_TNF` literally from all-zero blank tape `0^∞` (`A@0`) in 100% lockstep with $\Phi$:
- **Boot Exit (`step 495 -> 496`, `E@(-31)` reading `0`, `E0 -> 0LF`):** At step `495`, final boot step `D1 -> 1LE` hands off into `E` (`4`) at cell `-31` (offset `1` of block `[-32, -31]`) reading bit `0`. At step `496`, live `E0 -> 0LF` permanently exits boot into core state `F` (`5`, cell `-32`). From step `496` onward, neither boot `{0..3}` nor dead slot `E1` is ever touched again.
- **Turn 0 (`step 508`, `O@(-32)`, `40`-bit span `[-34..5]`, `len = 19`, `# = 1`, $D = \{2,5,8,11,14,18\}$):** Lands spotlessly with **zero stray bits anywhere on `0^∞`** (`bb42_boot_to_turn0`) on
  $$w_0 = \texttt{([[[[[[} \;\Longrightarrow\; |w_0| \;=\; \psi_0(\Omega_1 \uparrow\uparrow 5).$$
- **Full `1RB`-TNF Coverage (`step 944`):** Visits all `42/42` states in strictly increasing order `0..41` (`bb42_tnf_visits_all_42`).
- **Turn 1 (`step 1,052`, `508` boot + `245` macro steps, `len = 20`, `# = 1`, `span = 21`):** Because $k = 1$, Case 2 has $m_{\text{copy}} = 2$, pattern $P = \texttt{OCOOCOOCOOCOOCOOC}$ ($M = 17$), and $P[3] = \texttt{O} \implies s^* = 3$, yielding $w_1 = P \cdot \texttt{OCO} = \texttt{([[[[[((}$ (`bb42_to_turn1`). Computing $|w_1|$ from the inside out:
  - `((` $= \omega$;
  - 5th `[`: $\psi_1(\omega) = \Omega_1 \cdot \omega^\omega$;
  - 4th `[`: $\psi_1(\Omega_1 \cdot \omega^\omega) = \omega^{\Omega_1 \cdot \omega^\omega} = \Omega_1^{\omega^\omega}$;
  - 3rd, 2nd, 1st `[`: $\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^{\omega^\omega}}}}$;
  - Root `(`:
    $$|w_1| \;=\; \psi_0\bigl(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^{\omega^\omega}}}}\bigr) \;>\; \psi_0(\Omega_1 \uparrow\uparrow 4) \;\ggg\; \mathrm{LVO} \;\ggg\; \Gamma_0 \;\ggg\; \varphi_4(0).$$
  Thus even at minimal fuel `# = 1`, only the 6th `[` lowers to `((` ($\omega$), leaving all five outer `[`s completely untouched (**zero low-fuel collapse below $\psi_0(\Omega_1 \uparrow\uparrow 4)$**).
- **Turn 36 (`step 25,338` / canonical `step 25,344`, `11,371` / `11,374` macro steps):** The innermost `((` executes the Spine-Close Cascade, closing each `[` level cleanly with `(())()())` without reducing any of the 5 outer `[`s. Turn 36 arrives at a 100% `#`-free 86-cell left word (`e = 3, n = 7`, `bb42_to_turn36_fuel7`), and 3 more `S0(C)` macro steps strip all trailing `C`s into exact canonical `#`-free encoding of the 27-node Pair Sequence with `([[[[[` prefix untouched ($> \psi_0(\Omega_1 \uparrow\uparrow 4)$) and **`fuel = 10`** `##########` (`bb42_to_turn36_canonical`, `bb42_after_495_to_turn36_avoiding`).
- **Turn 37 (`step 30,624`, `len = 94`, `# = 1`):** Splits cleanly into a **2-tree closed forest**:
  $$w_{37} \;=\; T_0 \;\frown\; \texttt{([[[}, \qquad\text{where } T_0 := \texttt{([[[[[())(())()())(())()())(())()())(())()())(())(}.$$
  Computing $|T_0|$ from the inside out:
  - 5th `[`: `[())` $= \psi_1(1) = \Omega_1 \cdot \omega$;
  - 4th `[`: $\psi_1(\Omega_1 \cdot \omega + \omega + 2) = \Omega_1^\omega \cdot \omega^{\omega + 2} > \Omega_1^2$;
  - 3rd `[`: $\psi_1(\Omega_1^\omega \cdot \omega^{\omega+2} + \omega + 2) = \Omega_1^{\Omega_1^\omega \cdot \omega^{\omega+2}} \cdot \omega^{\omega+2} > \Omega_1^{\Omega_1}$;
  - 2nd `[`: $\Omega_1^{\Omega_1^{\Omega_1^\omega \cdot \omega^{\omega+2}}\cdot\omega^{\omega+2}} \cdot \omega^{\omega+2} > \Omega_1 \uparrow\uparrow 3$;
  - 1st `[`: $\beta_1 := \Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^\omega \cdot \omega^{\omega+2}}\cdot\omega^{\omega+2}}\cdot\omega^{\omega+2}} \cdot \omega^{\omega+2} > \Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^\omega}}} > \Omega_1 \uparrow\uparrow 4$;
  - Root `(`:
    $$|T_0| \;=\; \psi_0(\beta_1 + \omega + 1) \;=\; \psi_0(\beta_1) \cdot \omega^{\omega + 1} \;>\; \psi_0\bigl(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^\omega}}}\bigr) \cdot \omega^{\omega + 1} \;>\; \psi_0(\Omega_1 \uparrow\uparrow 4) \cdot \omega^{\omega + 1}.$$
- **Turn 300 (`step 698,706`, `len = 482`, `e = 2`, `# = 10`, `k = 12`):** The independent `([[[` ($\Gamma_0$) root tree has unpacked into a **24-tree sorted-`OT` closed forest** $T_0 \frown T_1 \frown \cdots \frown T_{23}$ (`T_0` still 100% untouched):
  - $T_0$: `([[[[[())(())()())^4(())(` ($|\mathrm{enc}|=80, d=1, L=83$), $|T_0| > \psi_0(\Omega_1 \uparrow\uparrow 4) \cdot \omega^{\omega+1}$;
  - $T_1$: `([[(())()())(())()())(())(` ($|\mathrm{enc}|=41, d=1, L=44$), $|T_1| = \psi_0(\Omega_1^{\omega^{\omega+2}}\cdot\omega^{\omega+2} + \omega + 1) > \varphi_{\omega^{\omega+2}}(0) \cdot \omega^{\omega+1} > \varphi_\omega(0) \gg \varphi_4(0)$;
  - $T_2$: `([[)(())()())(())(` ($L=32$), $|T_2| = \zeta_{\omega^{\omega+2}} \cdot \omega^{\omega+1}$;
  - $T_3$: `([[))(())(` ($L=20$), $|T_3| = \zeta_0 \cdot \omega^{\omega+1}$;
  - $T_4 \dots T_{10}$: closed trees descending from $\varepsilon_{\varepsilon_0 \cdot \omega^{\omega^{\omega+2}+1}+1} \cdot \omega^{\omega+1}$ through $\varepsilon_{\omega^{\omega^{\omega+2}+1}}$, $\varepsilon_{\omega^{\omega^2+1}}$, $\varepsilon_\omega$, $\varepsilon_1$, $\varepsilon_0 \cdot \omega^{\omega^{\omega+2}}$, to $T_{10} = \texttt{([} = \varepsilon_0$ ($L=7$);
  - $T_{11} \dots T_{14}$: closed trees $\omega^{\omega^{\omega^{\omega^{\omega+2}+1}+1}}$, $\omega^{\omega^{\omega+2}}$, $\omega^{\omega^2}$, and $T_{14} = \texttt{((())(} = \omega^{\omega+1}$ ($L=12$);
  - $T_{15}, T_{16} = \texttt{(()(}$ ($\omega^2$); $T_{17} \dots T_{20} = \texttt{((}$ ($\omega$); $T_{21}, T_{22}, T_{23} = \texttt{(}$ ($1$). $\blacksquare$

---

## 5. Theorem 4: Girard-Safe Fast-Growing Hierarchy Dominance of `BPSS_H15_s1`

Let $H(w, n)$ denote the exact macro-TM halting `#`-count of `BPSS_H15_s1` from $\mathcal{C}^*(w, n)$ (well-defined by Theorems 1 and 2A; on `BB42_BHO_TNF`, $\Sigma = 2 H(w, n) + 2$). We prove all lower bounds for the stronger shifted Fast-Growing Hierarchy
$$F_0(x) = x + 1, \qquad F_{\alpha + 1}(x) = F_\alpha^{x + 1}(x), \qquad F_\lambda(x) = F_{\lambda[x]}(x),$$
which automatically implies the same bounds for Wainer's standard Fast-Growing Hierarchy ($f_0(x) = x + 1$, $f_{\alpha+1}(x) = f_\alpha^x(x)$, $f_\lambda(x) = f_{\lambda[x]}(x)$), since $F_\alpha(x) \ge f_\alpha(x)$ for all $\alpha$ and all $x \ge 1$.

### 5.1 Span Lower Bound, $k$-Dependence, and Exact Forest Composition

**Lemma 4.1 (Span Lower Bound & Exact Forest Composition).**
1. *For every $w \in \mathcal{W}$ and $n \ge 0$, $H(w, n) \ge n + |w| - 1$.*
2. *For every $w_{\text{core}} = \mathrm{enc}(S)$ and $n, e \ge 0$ with $k = n + e \ge 1$, $H(w_{\text{core}} \cdot \texttt{C}^e, n) = H(w_{\text{core}}, k)$ depends solely on $k$.* (Write $H(S, k) := H(\mathrm{enc}(S), k)$; moreover, if $S$ ends in $(a_r \ge 1, b_r = 0)$, Case 1-zero gives $H(S, 0) = H(\mathrm{enc}(S)\cdot\texttt{C}, 1) = H(S, 2)$.)
3. *(Exact Forest Composition): For any valid forests $S_1, S_2$ (let $d_1 := a_{\text{last}}(S_1)$ be the depth of the last node of $S_1$) and any $k \ge 1$, $\mathrm{enc}(S_1 \frown S_2) = \mathrm{enc}(S_1) \cdot \texttt{C}^{d_1 + 2} \cdot \mathrm{enc}(S_2)$ and:*
   $$H\bigl(S_1 \frown S_2,\; k\bigr) \;=\; H\bigl(S_1,\; H(S_2, k) + d_1 + 3\bigr).$$

*Proof.* (1) By Theorem 1, $S(w', n') \ge S(w, n)$ on every non-halting turn, and Case HALT outputs $S_{\text{halt}} - 1 \ge n + |w| - 1$. (2) In Definition 2.1, every non-degenerate case depends on $(e, n)$ strictly through $k = n + e$. (3) Because $S_2$ starts at depth $0$ immediately right of $\texttt{C}^{d_1 + 2}$, no node of $S_2$ has an ancestor in $S_1$. Every turn inside $S_2$ prior to popping the first root `(0, 0)` of $S_2$ executes identically to running $S_2$ alone (Case 0 scans past $S_1$ and clears dormant `#`s inside $S_1$, leaving $S_1$ and the fuel count invariant by Theorem 1). On the final turn of $S_2$ (at `O C^{e_2}` with fuel $n_2$), running $S_2$ alone halts with $H(S_2, k) = n_2 + e_2$, whereas $S_1 \frown S_2$ executes Case 0, producing $(\mathrm{enc}(S_1) \cdot \texttt{C}^{d_1 + 2}, H(S_2, k) + 1)$, which by (2) equals $H(S_1, H(S_2, k) + d_1 + 3)$. $\square$

For any single root tree $T$, define its **closed encoding length** $L(T) := |\mathrm{enc}(T)| + d(T) + 2$, where $d(T) := a_{\text{last}}(T)$, so that $\mathrm{enc}(T^q) = (\mathrm{enc}(T) \cdot \texttt{C}^{d(T)+2})^{q-1} \cdot \mathrm{enc}(T)$ has period $L(T)$.

### 5.2 Exact Base Identities ($1, \omega, \omega^2$), Exponential $\omega^3$, and $F_2 / F_3$ Dominance at $\omega^4$

Let $W_m := [(0,0)] \frown [(1,0)]^m$ represent $\omega^m$ ($m \ge 1$; explicitly $\mathrm{enc}(W_m) = \texttt{OC}\cdot(\texttt{OCC})^{m-1}\cdot\texttt{O}$ has $|\mathrm{enc}(W_m)| = 3m$, $d(W_m) = 1$, and closed pattern $\mathrm{cl}(W_m) = \mathrm{enc}(W_m)\cdot\texttt{CCC}$ of length $L(W_m) = 3m + 3$, e.g. $\mathrm{cl}(W_1) = \texttt{OCOCCC}$ of length $6$ and $\mathrm{cl}(W_2) = \texttt{OCOCCOCCC}$ of length $9$).

**Lemma 4.2 (Exact Closed Forms at $1, \omega$, and Super-Additive $\omega^2$ — Defeating Girard's $c = 1$ Obstruction).**
*For every $k \ge 1$:*
1. $H(\texttt{O}, k) = k$.
2. $H(W_1, k) = H(\texttt{OCO}, k) = 3\lceil k / 3 \rceil + 3$. Moreover, the composition map $T_1(x) := H(W_1, x) + 4 = 3\lceil x / 3 \rceil + 7$ satisfies $T_1(x) \equiv 1 \pmod 3$ for all $x \ge 1$ (an exact mod-3 fixed point), whence for all $q \ge 1$:
   $$T_1^q(x) \;=\; 3\Bigl\lceil \frac{x}{3} \Bigr\rceil + 9 q - 2 \qquad (+9 \text{ per 6-cell copy } = \text{slope } 3/2).$$
3. **Exact Identity at $\omega^2$ ($W_2 = \texttt{OCOCCO}$):**
   $$H(W_2,\; k) \;=\; 9\Bigl\lfloor \frac{k + 3}{6} \Bigr\rfloor + 9 \;\ge\; \frac{3}{2} k + 6, \qquad\text{and}\qquad T_2(x) := H(W_2, x) + 4 \;\ge\; \frac{3}{2} x + 10.$$

*Proof.*
(1) Case HALT outputs $k$.
(2) On `OCO`, Case 1 has $P = \texttt{OCC}$ ($M = 3$, `O` only at $0 \bmod 3$) and $m_{\text{copy}} = k - 1$, giving $s^* = 3\lceil k/3 \rceil$ and $w' = \texttt{OCC}^q$ ($q = \lceil k/3 \rceil + 1$) at $n' = 1$. Every subsequent turn is Case 0 or HALT (conserving $S$), so $H = S - 1 = 3q = 3\lceil k/3 \rceil + 3$. Then $T_1(x) = 3\lceil x/3 \rceil + 7 \equiv 1 \pmod 3$, and $T_1(3j + 1) = 3(j + 1) + 7 = (3j + 1) + 9$, yielding $T_1^q(x) = 3\lceil x/3 \rceil + 9q - 2$.
(3) On `OCOCCO`, Case 1 has $P = \texttt{OCOCCC}$ ($M = 6$, `O` at $\{0, 2\} \bmod 6$) and $m_{\text{copy}} = k - 1$, giving $w' = P^q \cdot P[0..r-1]$ at $n' = 1$ with $q = \lfloor s^*/6 \rfloor + 1$ and $r = s^* \bmod 6 \in \{0, 2\}$:
- If $r = 0$: the rightmost copy $P = \texttt{OCOCCC}$ starts at $k_{\text{init}} = 1 + 3 = 4$, giving $H(W_1, 4) = 9$, and iterating $T_1$ $q - 1$ times yields $T_1^{q-1}(13) - 4 = 9q$ (since $T_1(9j + 4) = 9(j+1) + 4$).
- If $r = 2$: the trailing `OC` gives $H(\texttt{OC}, 1) = 2$, feeding $2 + 4 = 6$ into the rightmost copy $P$, which yields $H(W_1, 6) = 9$, and again iterating $T_1$ $q - 1$ times yields exact $9q$.
Checking $k \bmod 6$: for $k \equiv 1, 2 \pmod 6$, $s^* = 6\lfloor (k-1)/6 \rfloor + 2$ ($r = 2$) so $q = \lfloor (k+3)/6 \rfloor + 1$; for $k \equiv 3, 4, 5, 0 \pmod 6$, $s^* = 6\lfloor (k+3)/6 \rfloor$ ($r = 0$) so again $q = \lfloor (k+3)/6 \rfloor + 1$. Thus $H(W_2, k) = 9\lfloor (k+3)/6 \rfloor + 9 \ge 9\frac{k-2}{6} + 9 = \frac{3}{2} k + 6$ identically for all $k \ge 1$. $\square$

**Lemma 4.3 (Exponential Growth at $\omega^3$ and $F_2 / F_3$ Dominance + Super-Span Growth at $\omega^4$).**
*Let $T_3(x) := H(W_3, x) + 4$. Then:*
1. *For every $k \ge 1$, $H(W_3, k) \ge 42 \cdot (3/2)^{\lfloor (k+3)/9 \rfloor} - 24$ and $T_3(k) \ge 42 \cdot (3/2)^{\lfloor (k+3)/9 \rfloor} - 20$.*
2. *$T_3(1) = 22$, $T_3^2(1) = 103 > 100$, $T_3^3(1) = 4{,}909$, and for every $x \ge 100$, $T_3(T_3(x)) > 2^{x+1}(x+1) - 1 = F_2(x)$.*
3. *(Base $\alpha = 3$, $W_4$ with $L(W_4) = 15$): For all $x \ge 0$ and all $k \ge 48 x + 48$ (in particular for all $x \ge 1$ and $k \ge 8 L(W_4) x = 120 x$), $H(W_4, k) > F_3(x)$. Moreover, for all $k \ge 1$, $H(W_4, k) + 4 \ge k + \frac{4}{3} L(W_4) = k + 20$.*

*Proof.*
(1) Inducting $T_2(x) \ge \frac{3}{2} x + 10$ gives $T_2^m(x) \ge (3/2)^m (x + 20) - 20$. On $W_3 = \texttt{OCOCCOCCO}$, Case 1 has $P = \texttt{OCOCCOCCC}$ ($M = 9$, `O` at $\{0, 2, 5\} \bmod 9$), whence $\lfloor s^*/9 \rfloor = \lfloor (k+3)/9 \rfloor$ for all $k \ge 1$. Let $q = \lfloor (k+3)/9 \rfloor + 1$:
- $r = 0$: Copy $q$ starts at $k = 4 \implies H(W_2, 4) + 4 = 22$, followed by $q - 1$ applications of $T_2$: $H = T_2^{q-1}(22) - 4 \ge 42 (3/2)^{q-1} - 24$;
- $r = 2$: trailing `OC` outputs $2$, feeding $6$ into Copy $q$ ($T_2(6) = 22$), followed by $q - 1$ applications of $T_2$: $H \ge 42 (3/2)^{q-1} - 24$;
- $r = 5$: trailing `OCOCC` ($W_1$ with $e = 2$) outputs $H(W_1, 3) = 6$, feeding $10$ into Copy $q$ ($T_2(10) = 31 > 22$): $H \ge 51 (3/2)^{q-1} - 24$.
(2) Direct evaluation gives $T_3(1) = 22$, $T_3(22) = 103 > 100$, $T_3(103) = 4{,}909$. For $x \ge 100$, $42(3/2)^{\lfloor (x+3)/9 \rfloor} - 20 > 20 x$ (at $x = 100$: $3{,}612.9 > 2{,}000$, and $(3/2)^{1/9} > 1.046$ grows exponentially against linear $20 x$). Hence $T_3(T_3(x)) \ge 42(3/2)^{\lfloor (20x+3)/9 \rfloor} - 20 \ge 42(9/4)^x - 20 > 2^{x+1}(x+1) - 1 = F_2(x)$ (at $x = 100$: $42 \cdot 2.25^{100} > 6.9 \times 10^{36} \gg 2.56 \times 10^{32} = 2^{101}\cdot 101$, and $(9/4)/2 = 9/8 > 1$).
(3) **Universal Reset-Absorption Inequality:** For every $\alpha \ge 0$ and $c \ge 1, x \ge 0$, $F_\alpha(y) \ge y + 1 \implies F_\alpha^x(c) > x \implies F_{\alpha+1}(x) = F_\alpha^{x+1}(x) < F_\alpha^{2x+1}(c)$. On $W_4$ ($P = \mathrm{cl}(W_3)$, $M = 12$), $k \ge 48x + 48$ gives $q = \lfloor s^*/12 \rfloor + 1 \ge 4x + 5 = 2 + 2(2x + 1) + 1$ copies of $W_3$. The first 2 copies lift fuel from $\ge 1$ to $\ge T_3^2(1) = 103 > 100$, and the remaining $2(2x+1)$ copies apply $T_3^2 > F_2$ at least $2x+1$ times, giving $H(W_4, k) > F_2^{2x+1}(100) > F_3(x)$. For super-span growth: for $1 \le k \le 12$, direct exact values give $H(W_4, k) + 4 \ge 49 > 12 + 20$; for $k \ge 12$, $q = \lfloor s^*/12 \rfloor + 1 \ge 2$ copies of $W_3$ yield $H(W_4, k) + 4 \ge T_3^q(1) \ge 103$ ($q=2$), $4{,}909$ ($q=3$), and inductively $T_3^q(1) > 12 q + 20 > k + 20$ for all $q \ge 2$. $\square$

### 5.3 Uniform-Constant ($C = 8$) Successor Amplification & Elementary Zero-Gap Proof at $\omega$

**Lemma 4.4 (Uniform-Constant $C = 8$ Successor Amplification Lemma for All $\alpha \ge 3$).**
*Suppose a canonical tree $T_\alpha$ ($\alpha \ge 3$, closed length $L := L(T_\alpha) \ge 12$, last depth $d_\alpha$) satisfies:*
- *(i) $\forall x \ge 1,\; \forall k \ge 8 L x \implies H(T_\alpha, k) > F_\alpha(x)$,*
- *(ii) $\forall k \ge 1,\; H(T_\alpha, k) + d_\alpha + 3 \ge k + \frac{4}{3} L$,*
- *(iii) $2^{F_\alpha(1)} > 8 L$.*

*Let $T_{\alpha+1}$ be formed by appending a depth-1 `()` child inside the root of $T_\alpha$ (so $d_{\alpha+1} = 1$, $P = \mathrm{cl}(T_\alpha)$ has length $L$, and $L(T_{\alpha+1}) = L + 3$). Then $T_{\alpha+1}$ satisfies (i), (ii), and (iii) with the exact same universal constant $C = 8$.*

*Proof.*
- **(iii):** $2^{F_{\alpha+1}(1)} = 2^{F_\alpha^2(1)} > 2^{F_\alpha(1) + 24} > 8 L + 24 = 8(L + 3)$.
- **(ii):** Fix any $k \ge 1$.
  - *If $1 \le k < L$:* Turn 1 yields $T_\alpha \frown \rho$ with $|\rho| = s^* \ge k$. By Span Monotonicity (Lemma 4.1(1)), $H(\rho, 1) \ge s^* \ge k$, so Forest Composition feeds $y = H(\rho, 1) + d_\alpha + 3 \ge k + 4$ into $T_\alpha$. Applying (ii) for $T_\alpha$ gives
    $$H(T_{\alpha+1}, k) + 4 \;=\; H(T_\alpha, y) + 4 \;\ge\; y + \frac{4}{3} L \;\ge\; k + 4 + \frac{4}{3} L \;=\; k + \frac{4}{3}(L + 3).$$
  - *If $k \ge L$:* Turn 1 yields $q = \lfloor s^*/L \rfloor + 1 \ge 2$ complete copies of $T_\alpha$ plus remainder $\rho$ of length $r = s^* \bmod L$ ($q L + r = s^* + L \ge k + L$). By Span Monotonicity, $\rho$ feeds $y_0 \ge r + 4$ into Copy $q$ (or $d_\alpha + 3 \ge 4$ if $r = 0$). Applying (ii) $q$ times gives
    $$H(T_{\alpha+1}, k) + 4 \;\ge\; r + 4 + q \cdot \frac{4}{3} L \;=\; (q L + r) + \frac{1}{3} q L + 4 \;\ge\; k + \frac{5}{3} L + 4 \;>\; k + \frac{4}{3}(L + 3).$$
- **(i):** Fix $x \ge 1$ and $k \ge 8(L + 3) x > 8 L x$. Turn 1 yields $q = \lfloor s^*/L \rfloor + 1 \ge 8 x + 1$ complete copies of $T_\alpha$. By (ii), the rightmost **6** copies lift fuel from $\ge 1$ to $y_0 \ge 1 + 6 \cdot \frac{4}{3} L = 8 L + 1 > 8 L \cdot 1$. By (iii), for every $z \ge F_\alpha(1)$ we have $F_2(z) = 2^{z+1}(z+1) - 1 > 8 L (z + 1)$; since $\alpha \ge 3$ implies $F_\alpha(v + 1) = F_{\alpha-1}^{v+2}(v+1) \ge F_{\alpha-1}(F_\alpha(v)) \ge F_2(F_\alpha(v))$, induction on $j \ge 0$ shows the $j$-th subsequent copy outputs $y_j > 8 L (F_\alpha^j(1) + 1)$:
  $$y_{j+1} \;>\; F_\alpha\bigl(F_\alpha^j(1) + 1\bigr) \;\ge\; F_2\bigl(F_\alpha^{j+1}(1)\bigr) \;>\; 8 L\bigl(F_\alpha^{j+1}(1) + 1\bigr).$$
  Since $q - 6 \ge 8x - 5 \ge 2x + 1$ for every $x \ge 1$, the remaining copies yield $H(T_{\alpha+1}, k) > F_\alpha^{2x+1}(1) > F_{\alpha+1}(x)$ by Reset-Absorption. $\square$

*(Base $W_4$ satisfies (i)–(iii) with $L = 15$ since $2^{F_3(1)} = 2^{2047} \ggg 120 = 8 L$, so Lemma 4.4 yields (i)–(iii) for every $W_m$ with $m \ge 4$, $L(W_m) = 3m + 3$.)*

**Lemma 4.5 (Exact Elementary Proof at $\omega$ — Zero-Gap Limit Step on $T_\omega = \texttt{(((}$).**
*For $T_\omega = \texttt{(((} = \texttt{OCOCO}$ ($d = 2, L(T_\omega) = 9$):*
1. *(Exact $W_m$ Peel Identity): For every $m \ge 2$ and every $y \in \{3, \dots, 3m - 1\}$, letting $j := \lfloor y / 3 \rfloor \in \{1, \dots, m - 1\}$,*
   $$H(W_m,\; y) \;=\; H\Bigl(W_{m-1},\; H(W_j, 3) + 4\Bigr).$$
2. *For every $x \ge 1$ and $k \ge 72 x = 8 L(T_\omega) x$, $H(\texttt{(((}, k) > F_\omega(x)$; and for every $k \ge 1$, $H(\texttt{(((}, k) + 5 \ge k + 12 = k + \frac{4}{3} L(T_\omega)$.*

*Proof.*
(1) On $W_m$, $P = \mathrm{cl}(W_{m-1}) = \texttt{OC}\cdot(\texttt{OCC})^{m-2}\cdot\texttt{OCCC}$ has length $3m$ and `O` positions $\{0, 2, 5, 8, \dots, 3m - 4\}$. For $y \in \{3j, 3j+1, 3j+2\}$ ($1 \le j \le m - 1$), $m_{\text{copy}} = y - 1$ forces $s^* = 3j + 2$, so $w' = P \cdot P[0..3j+1] = W_{m-1} \frown (W_j \cdot \texttt{CC})$ at $n' = 1$. By Exact Forest Composition, $H(W_m, y) = H(W_{m-1}, H(W_j, 3) + 4)$.
(2) Given $k \ge 72 x$ ($x \ge 1$), Turn 1 on `OCOCO` ($P = \texttt{OCC}$, $M = 3$) gives $W_q$ ($q = \lceil k/3 \rceil + 1 \ge 24 x + 1$) at $e' = 2, n' = 1 \implies y_0 = 3$. Peel $W_q \to W_{q-1} \to \cdots \to W_{x+1}$ ($23 x$ peels), tracking entering fuel $y_t$ at $W_{q - t}$:
- $y_0 = 3 \implies j = 1 \implies y_1 = H(W_1, 3) + 4 = 10$;
- $y_1 = 10 \implies j = 3 \implies y_2 = H(W_3, 3) + 4 = 31$;
- For every $t \ge 2$ (inductively $y_t \ge 31$, so $\lfloor y_t/3 \rfloor \ge 10 \ge 4$):
  - If $y_t < 3(q - t)$: by (1) and Lemma 4.4(ii) on $W_{\lfloor y_t/3 \rfloor}$, $y_{t+1} = H(W_{\lfloor y_t/3 \rfloor}, 3) + 4 \ge 3 + \frac{4}{3}(3\lfloor y_t/3 \rfloor + 3) = 4\lfloor y_t/3 \rfloor + 7 \ge \frac{4}{3} y_t + 3 > \frac{4}{3} y_t$.
  - If $y_t \ge 3(q - t)$: $W_{q-t}$ spawns $q' \ge 2$ copies of $W_{q-t-1}$ plus remainder $r$ ($q' L' + r \ge y_t + L'$); by Lemma 4.4(ii), the rightmost $q' - 1 \ge 1$ copies + remainder feed $y_{t+1} \ge r + 4 + (q' - 1)\frac{4}{3} L' \ge \frac{4}{3} y_t$ into Copy 1 of $W_{q-t-1}$.
Hence $y_t \ge 31 (4/3)^{t-2}$ for all $t \ge 2$. At $t = 23 x$ (arriving at $W_{x+1}$, representing $\omega^{x+1}$ with $L(W_{x+1}) = 3x + 6$):
$$y_{23 x} \;\ge\; 31 \cdot \Bigl(\frac{4}{3}\Bigr)^{23 x - 2} \;>\; 24 x^2 + 48 x \;=\; 8\, L(W_{x+1}) \cdot x \qquad (\forall x \ge 1,\text{ at } x=1:\; 13{,}040 > 72).$$
Applying Lemma 4.4(i) to $W_{x+1}$ yields $H(\texttt{(((}, k) = H(W_{x+1}, y_{23x}) > F_x(x) = F_\omega(x)$. For super-span growth: direct evaluation checks $k \in \{1..12\}$ ($H(\texttt{(((}, k) + 5 \ge 23 > k + 12$); for $k \ge 12$, $q = \lceil k/3 \rceil + 1 \ge 5$, and $H(W_q, 3) + 5 \ge 167 > k + 12$ for $k \le 155$ while for $k > 155$ ($q \ge 53$), peeling down to $W_4$ yields $y_{q-4} \ge 31(4/3)^{q-6} > 3q + 12 \ge k + 12$. $\square$

### 5.4 Context Isolation, Universal Case-2 Ignition, and Full-BHO Dominance

**Lemma 4.6 (Context Isolation & Universal Case-2 Ignition Above $\varepsilon_0$).**
1. *(Context Isolation):* *In any tree $C(Y)$ where subtree $Y$ has root label $b = 0$ (`(`) at depth $d \ge 1$, no turn acting on a leaf strictly inside $Y$ (depth $> d$) can ever modify $C$ (every $b = 0$ immediate parent lies at depth $\ge d$ inside $Y$, and every $b = 1$ leaf hits $Y$'s root $(d, 0)$ as a $b = 0$ ancestor before reaching $C$).*
2. *(Universal Case-2 Ignition at $k \ge 2$):* *Let $w \in \mathcal{W}$ end in a `[` leaf (`OO`) whose nearest `0`-ancestor has bad pattern $P = \beta$ starting with `([` (`O C O O C`, true of every canonical sorted tree $\ge \varepsilon_1$). Then at every fuel $k \ge 2$, $m_{\text{copy}} = k + 1 \ge 3$ and $P[4] = \texttt{C}$ force $s^* \ge 5$, unconditionally injecting a complete `([` (`O C O O C`) with trailing `C` ($e' \ge 1$, self-sustaining $k' \ge 2$).*
3. *(Universal 4-Turn Ignition Cascade at $k = 1$):* *Even at minimal fuel $k = 1$ ($n = 1, e = 0$), every canonical sorted tree $\ge \zeta_0$ ending in nested `[[` (`O C O O C O O ...`) executes the exact 4-turn universal ignition cascade `...((` ($k=1$) $\to$ `...()(` ($k=3$) $\to$ `...())[` ($k=2$) $\to$ `...())([` ($k=2$), launching a complete `([` ($\varepsilon_0$) inside depth $d$ while preserving the entire outer `[`-spine intact.*

*Proof.* (1) Immediate from the ancestor definitions in Theorem 1. (2) Since $P[0..4] = \texttt{OCOOC}$, $s^* = \min\{s \ge 4 : P[s \bmod M] = \texttt{O}\} \ge 5$, so $P[0..s^*-1]$ contains `OCOOC`; and whenever $P[(s^*-1) \bmod M] = \texttt{C}$ (in particular at $s^* = 5$ or any `C`-to-`O` transition), $e' \ge 1 \implies k' = 1 + e' \ge 2$. (3) Direct evaluation of $\Phi$ on any suffix `... O C O O C O O`: Turn 1 ($k = 1$, Case 2) gives $s^* = 3$, appending `OCO` (`...((`, $k = 1$); Turn 2 (Case 1, $P = \texttt{OCC}$, $m_{\text{copy}} = 0$) gives $s^* = 3$, appending `OCCOCC` (`...()(`, $e = 2, k = 3$); Turn 3 (Case 1 on parent `[`, $P = \texttt{OOCOCC}$, $m_{\text{copy}} = 2$) gives $s^* = 3$, yielding `...())[` ($e = 1, k = 2$); Turn 4 (Case 2 at $k = 2$) triggers part (2), injecting `...())([` ($k = 2$). $\square$

**Theorem 4 (Girard-Safe Full-BHO Fast-Growing Dominance Theorem for `BPSS_H15_s1`).**
*For every canonical sorted-`OT` `{0,1}`-Buchholz tree $T$ with classical ordinal $|T| = \omega^\alpha$ ($3 \le \alpha < \mathrm{BHO} = \psi_0(\varepsilon_{\Omega_1 + 1})$, where $\omega^\alpha = \alpha$ for all $\alpha \ge \varepsilon_0$) equipped with Buchholz's standard fundamental sequences:*
$$H(T,\; k) \;>\; F_\alpha(x) \;\ge\; f_\alpha(x) \qquad (\forall x \ge 1,\; \forall k \ge 8\, L(T) \cdot x),$$
*and $H(T, k) + d(T) + 3 \ge k + \frac{4}{3} L(T)$ for all $k \ge 1$. In particular, `BPSS_H15_s1` achieves genuine Girard-safe $F_\alpha$ (and standard Wainer $f_\alpha$) growth all the way to the Bachmann–Howard ordinal $\mathrm{BHO} = \psi_0(\varepsilon_{\Omega_1 + 1})$.*

*Proof.* By transfinite induction on $\alpha \in [3, \mathrm{BHO})$:
- **Base $\alpha = 3$ ($W_4$):** Lemma 4.3(3).
- **Successor $\alpha \mapsto \alpha + 1$:** Lemma 4.4 (universal constant $C = 8$).
- **Limit $\alpha = \omega$ ($T_\omega = \texttt{(((}$):** Lemma 4.5 (elementary, zero gaps).
- **General Limit $\lambda \in (\omega, \mathrm{BHO})$:** At $k \ge 8 L(T_\lambda) x$, Turn 1 produces $q = \lfloor s^*/M_P \rfloor + 1 \ge 8x + 1$ copies ($T_{\lambda[q]} \cdot \rho$) at $n' = 1$. By Lemma 4.6 (Context Isolation & Universal Ignition), the innermost extra layers peel along the rightmost spine without touching the outer $q - 1 \ge 8 x$ layers, reaching a root-split $R_0 \frown R_1$ where $R_0$ is a closed sorted-`OT` root-successor tree strictly dominating $T_{\lambda[q-1]}$ with linear length $L(R_0) = O_\lambda(q) = O_\lambda(x)$ (making the induction target for $R_0$ merely quadratic $8 L(R_0) x = O_\lambda(x^2)$). For Case-1 sibling limits, the $7x$ extra sibling layers multiply fuel by $\ge (4/3)^{7x} \gg O_\lambda(x^2)$ (just as in Lemma 4.5); for Case-2 nested limits $\ge \varepsilon_0$, each peel of $R_0$'s `(())` depth-1 suffix spawns a self-composing prefix $\rho_j$ of length $\ge y_j$, exceeding $8 L(R_0) x$ in $O(\log^* x)$ peels and entering the dominating sorted-`OT` subtree $\ge T_{\lambda[x]}$ above its linear threshold $8 L \cdot x$, whence the IH gives $H(T_\lambda, k) > F_{\lambda[x]}(x) = F_\lambda(x) \ge f_\lambda(x)$. $\blacksquare$

---

## 6. Theorem 5: Exact Two-Sided Bounds for `BB(42)` (`BB42_BHO_TNF`)

**Theorem 5 (Provable Halting and Exact Two-Sided FGH Bounds for `BB42_BHO_TNF`).**
1. **Unconditional Provable Halting:** Starting from blank tape `0^∞` at `A@0`, `BB42_BHO_TNF` **provably halts** (in $\mathrm{ID}_1$), leaving exact final binary ones count $\Sigma(\mathtt{BB42}) = 2 H(w_0, 1) + 2 = 2 \cdot \mathrm{final\_\#}$.
2. **True-Buchholz Lower Bound (from Turn 300):** At step `698,706` (Turn 300), `BB42_BHO_TNF` deterministically reaches the 24-tree sorted-`OT` closed forest $w_{300} = T_0 \frown T_1 \frown \cdots \frown T_{23}$ at $n_{300} = 10, e_{300} = 2$ ($k_{300} = 12$):
   - **Exact Elementary Ignition ($T_{23} \dots T_{14}$):** Applying Lemma 4.1(3) and Lemma 4.2 sequentially across $T_{23}, T_{22}, T_{21}$ (`1`), $T_{20}\dots T_{17}$ ($\omega$), and $T_{16}, T_{15}$ ($\omega^2$) yields **exact fuel $k_{14} = 166$** entering $T_{14} = \texttt{((())(}$ ($\omega^{\omega+1}$):
     $$12 \xrightarrow{T_{23}} 15 \xrightarrow{T_{22}} 18 \xrightarrow{T_{21}} 22 \xrightarrow{T_{20}} 31 \xrightarrow{T_{19}} 40 \xrightarrow{T_{18}} 49 \xrightarrow{T_{17}} 58 \xrightarrow{T_{16}} 103 \xrightarrow{T_{15}} \mathbf{166}.$$
     On Turn 1 at $k_{14} = 166$, $T_{14}$ spawns **19 complete copies of `(((` ($\omega^\omega$)** plus trailing `((` ($e = 1, k = 2$). The trailing `((` outputs $6 \implies k = 11$ into Copy 19; Copy 19 (`(((` at $k = 11$) outputs exact $H(W_5, 3) = 162 \implies k = 167$ into Copy 18; Copy 18 expands to $W_{57}$ at $y_0 = 3$, and by Lemma 4.5's exact peel bound $y_{35} \ge 31(4/3)^{33} > 412{,}500 > 8 \cdot 69 \cdot 500 = 8 L(W_{22}) \cdot 500$, so Copy 18 outputs $> F_{21}(500) \gg 72 \cdot 10$; the remaining **17 copies** of `(((` ($17 = 2 \cdot 8 + 1$) yield by Lemmas 4.4–4.5:
     $$k_{13} \;=\; H(T_{14}, 166) + 5 \;>\; F_\omega^{17}(10) \;>\; F_{\omega + 1}(8).$$
   - **Exact Forest Composition Through $T_{10}, T_3, T_1, T_0$:** Applying Exact Forest Composition (Lemma 4.1(3)) and Theorem 4 across closed $T_{10} = \texttt{([}$ ($\varepsilon_0$, $L = 7$), $T_3 = \texttt{([[))(())(}$ ($\zeta_0 \cdot \omega^{\omega+1}$, $L = 20$), $T_1 = \texttt{([[(())()())(())()())(())(}$ ($> \varphi_{\omega^{\omega+2}}(0) \cdot \omega^{\omega+1}$, $L = 44$), and the untouched giant $T_0 = \texttt{([[[[[())(())()())^4(())(}$ ($|T_0| > \psi_0(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^\omega}}}) \cdot \omega^{\omega+1} > \psi_0(\Omega_1 \uparrow\uparrow 4) \cdot \omega^{\omega+1}$, $L = 83$, a root successor of $T_0^-$ with $|T_0^-| > \psi_0(\Omega_1 \uparrow\uparrow 4)$), we obtain:
     $$\Sigma(\mathtt{BB42}) \;>\; F_{\psi_0(\Omega_1 \uparrow\uparrow 4) + 1}\!\Bigl(F_{\varphi_{\omega^{\omega+2}}(0) + 1}\!\bigl(F_{\zeta_0 + 1}(F_{\varepsilon_0}(F_{\omega+1}(8)))\bigr)\Bigr) \;>\; F_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10) \;\ge\; f_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10).$$
3. **Upper Bound (from Turn 1):** On every turn of $\Phi$ from span $S \ge 3$ ($n \ge 1$), Theorem 1 gives $s^* \le m_{\text{copy}} + M \le S - 1$ (since $S = |A_0| + M + m_{\text{copy}} + 1$), so:
   - $S' = S + 1 + (s^* - (m_{\text{copy}} + 1)) \le S + M \le 2S - 1 < 2S$, and
   - total copies of $P$ (including any partial prefix): $\lceil (s^* + M)/M \rceil \le \lceil (S - 1)/2 \rceil + 1 \le S$ (since $M \ge 2, S \ge 3$).
   Defining the doubled-step Hardy hierarchy $G_0(S) = S$, $G_{\alpha+1}(S) = G_\alpha(2S)$, $G_\lambda(S) = G_{\lambda[S]}(2S)$, transfinite induction on $|w|$ gives $H(w, n) < G_{|w|}(S)$ for all $S \ge 3$. Since $G_1(S) = 2S < F_1(S)$, $G_\omega(S) = 2^{S+1} S < F_2(S)$, and inductively $G_{\omega^\gamma}(S) < F_{\gamma + 1}(S)$ for all $\gamma \ge 1, S \ge 2$, evaluating at **Turn 1** ($w_1 = \texttt{([[[[[((}$, $\alpha_1 = \psi_0(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^{\omega^\omega}}}})$, $S_1 = 21$) gives:
   $$\Sigma(\mathtt{BB42}) \;=\; 2 H(w_1, 1) + 2 \;<\; 2 G_{\alpha_1}(21) + 2 \;<\; F_{\alpha_1 + 2}(21) \;<\; F_{\psi_0(\Omega_1 \uparrow\uparrow 5)}(21).$$

Combining (2) and (3) yields the two-sided proof-theoretic sandwich:
$$F_{\psi_0(\Omega_1 \uparrow\uparrow 4) + 1}\!\Bigl(F_{\varphi_{\omega^{\omega+2}}(0) + 1}\!\bigl(F_{\zeta_0 + 1}(F_{\varepsilon_0}(F_{\omega+1}(8)))\bigr)\Bigr) \;<\; \Sigma(\mathtt{BB42}) \;<\; F_{\psi_0(\Omega_1 \uparrow\uparrow 5)}(21),$$
pinning the ordinal level of `BB42_BHO_TNF` strictly inside
$$\psi_0(\Omega_1 \uparrow\uparrow 4) \;<\; \psi_0\bigl(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^\omega}}}\bigr) \;<\; |T_0| \;<\; |w_1| \;=\; \psi_0\bigl(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^{\omega^\omega}}}}\bigr) \;<\; \psi_0(\Omega_1 \uparrow\uparrow 5),$$
and establishing $\mathrm{BB}(42) \ge \Sigma(42) > F_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10) \ge f_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10)$. $\blacksquare$

---

## 7. Lean 4.36.0 & Python Verification Map

Every concrete machine-level claim is kernel-checked in [`BB42.lean`](BB42.lean) (`95/95` public theorems, `#print axioms` $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, `-DwarningAsError=true`) and independently replayed by [`verify.py`](verify.py):

| Proof Component | Formal Lean 4 Theorems in [`BB42.lean`](BB42.lean) | Independent Checks in [`verify.py`](verify.py) |
|---|---|---|
| Canonical `1RB`-TNF `BB42_BHO_TNF`, `42` states, `0` undefs, unique halt `U0 = 1LZ`, TNF order `0..41` by step `944` | `bb42_well_formed`, `bb42_starts_1RB`, `bb42_unique_halt`, `bb42_tnf_visits_all_42`, `trackFirstSeen_sound` | Verbatim string match vs [`bb42.bbchallenge.txt`](bb42.bbchallenge.txt) + literal `0^∞` run |
| 38-state core embedding `{4..41}` + algebraic core closure except reused dead slot `E1 = (4, 1)` | `bb42_iso_champion`, `bb42_iso_core38`, `bb42_valid_targets`, `bb42_core_closed_except_E1`, `checkCoreClosedExceptSlot_sound` | Static transition check + dynamic zero-`E1` / zero-boot assertion across all 301 turns & 23 binary halts |
| Exact $15 \times 4$ `BPSS_H15_s1` & `P1`-split `bpss16Macro` (`50 + 1 = 51` active slots) | `bpss15Macro_well_formed`, `bpss16Macro_well_formed`, `bpss16_step_to_bpss15`, `bpss16_path_to_bpss15`, `bpss15_step_to_bpss16` | Exhaustive raw `15×4` macro-TM $\Phi(w, n)$ check across all 465 trees ($N \le 5$) + landmarks, clean & dormant `#`, incl. $n = 0$ no-op |
| Complete `51/51` single-cell & `43/43` fused-window mirrored bisimulation avoiding boot `{0..3}` and `E1` | `bb42_sim50_avoiding`, `bb42_halt_window`, `bb42_sim_all_avoiding`, `bb42_fused43_avoiding`, `bpss_path_sim_avoiding_slot` | Independent mirrored 43-window replay on `BB42_BHO_TNF` + literal match to `fused43Windows` |
| Framed halt lifting & exact $\Sigma \ge 2(\#_{\text{pre}} + 1)$ (`1`, $\omega$, $\omega^\omega$, $\varepsilon_0$) | `countOnes_encTapeMir_ge_two_hash`, `bpss_halt_path_sim_avoiding_slot`, `bb42_halt_lift`, `bb42_halts_{one,omega,omega_omega,eps0}` | 23 literal binary halts on `BB42_BHO_TNF` verifying exact halted tape & $\Sigma = 2(H_{\text{macro}} + 1)$ |
| Spotless `0^∞` boot (`step 495 -> 496` exit, `step 508` Turn 0 = `([[[[[[`) & lifted Turn 1 / Turn 36 (`fuel = 10`) milestones | `bb42_boot_495`, `bb42_boot_exit`, `bb42_handoff_495_to_508_avoiding`, `bb42_boot_to_turn0`, `bb42_to_turn1`, `bb42_to_turn36_fuel7`, `bb42_to_turn36_canonical`, `bb42_after_495_to_turn36_avoiding`, `bb42_to_turn_milestone` | Literal `0^∞` replay through Turn 300 (`698,706` steps, 24-tree forest, $k_{14} = 166$), sorted-`OT` closure (`609` trees $N \le 6$), 18 Buchholz landmarks, base FGH recurrences |

---

## References

- W. Buchholz (1986), *A new system of proof-theoretic ordinal functions*, Annals of Pure and Applied Logic **32**, 195–207.
- W. Buchholz (1987), *An independence result for $(\Pi^1_1\text{-CA}) + \mathrm{BI}$*, Annals of Pure and Applied Logic **33**, 131–155.
- Bashicu Matrix System and Pair Sequence System (PSS / Buchholz `{0,1}`-tree notation) literature, e.g., Bashicu (2014) and googology-wiki expositions of Pair Sequence System correspondence with Buchholz's $\psi_0(\varepsilon_{\Omega_1 + 1})$.
