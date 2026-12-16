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
   - Under both the shifted fast-growing hierarchy $F_0(x) = x + 1, F_{\alpha+1}(x) = F_\alpha^{x+1}(x), F_\lambda(x) = F_{\lambda[x]}(x)$ and Wainer's standard hierarchy $f_0(x) = x + 1, f_{\alpha+1}(x) = f_\alpha^x(x), f_\lambda(x) = f_{\lambda[x]}(x)$ (which satisfies $F_\alpha(x) \ge f_\alpha(x)$ for all $\alpha, x \ge 1$) with Buchholz's (1987) explicit fundamental sequences on $\mathrm{OT} \cap \Omega_1$, `BPSS_H15_s1` defeats Girard's linear-growth obstruction already at $\omega^2$ ($H(\texttt{OCOCCO}, k) = 9\lfloor (k+3)/6\rfloor + 9 \ge \frac{3}{2} k + 6$, slope $3/2 > 1$), achieves exponential growth at $\omega^3$, satisfies context-uniform strong super-span growth $H_{U,d}(T, k) + d(T) + 3 \ge \frac{4}{3} k + \frac{4}{3} L(T)$ for all sorted-`OT` trees $|T| \ge \omega^4$, preserves the uniform linear threshold $k \ge 8 L(T) x$ ($x \ge 4$) across successors and all Case-1 / Case-2 limits via Universal Left-Prefix Preservation and exact unwinding, and achieves full $F_\alpha(x) \ge f_\alpha(x)$ dominance ($|T| = \omega^{1+\alpha}$, $3 \le \alpha < \mathrm{BHO}$) up to the Bachmann–Howard ordinal $\mathrm{BHO} = \psi_0(\varepsilon_{\Omega_1 + 1})$.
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
    - **Case 2 / Case 1-zero Accept (`F0:0(. .)` when $b_j = 0$):** The fused window `F0:0(..)` writes **`O #`** at $m, m+1$ (adding $+1$ `#`, so fuel becomes $m_{\text{copy}} = k + 1 \ge 1$) and exits left in `R:1`. `R:1` returns to anchor `#` at $v = p_q$, executes `R(#) -> O, R, G`, launching `G:0` at $v + 1$ on pattern $P = \beta = w_{\text{core}}[v..|w_{\text{core}}|-3]$ in Case 2 (or $P = w_{\text{core}}[v..|w_{\text{core}}|-2]$ in Case 1-zero, both of length $M = |P| \ge 2$ with queue $Q_0 = P[1..M-1] \cdot P[0]$) with fuel $m_{\text{copy}} = k + 1$.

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
1. *For every $\alpha, \beta, \gamma \in \mathcal{T}_1$: $\beta \triangleleft_1 \gamma \implies \alpha + \beta \triangleleft_1 \alpha + \gamma$, $\alpha \cdot \beta \triangleleft_1 \alpha \cdot \gamma$ (for $\alpha \neq 0$), and $\omega^\beta \triangleleft_1 \omega^\gamma$; moreover $+$, $\cdot$ (for $\alpha \neq 0$), and $\omega^\bullet$ preserve $\mathrm{Mon}$.*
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
- **Case 1 ($n + e \ge 1$):** Replaces rightmost spine subtree $p = \ell(F, \texttt{()})$ by $q \ge 1$ copies of $p^- = \ell(F)$ plus an optional proper prefix $Y$ of $p^-$ (strict whenever $r = s^* \bmod M > 0$, because $P[r] = \texttt{O}$ lies strictly before at least one `O` of $\mathrm{enc}(p^-)$). Since $\llbracket p \rrbracket = \sup_\omega(j \mapsto \llbracket p^- \rrbracket \cdot j)$ (for both $\ell = 0$ and $\ell = 1$), Lemma 3.3 gives $\llbracket (p^-)^q, Y \rrbracket = \llbracket p^- \rrbracket \cdot q + \llbracket Y \rrbracket \triangleleft_1 \llbracket p^- \rrbracket \cdot (q + 1) \triangleleft_1 \llbracket p \rrbracket$.
- **Case 2:** The nearest `0`-ancestor $v = \texttt{(} C(\texttt{[]}) \texttt{)}$ satisfies $\llbracket C(\texttt{[]}) \rrbracket = \sup_{\mathcal{T}_0}(x \mapsto g(x))$ with strictly monotone $h(x) := D_0(g(x))$ and $\llbracket v \rrbracket = \sup_\omega(j \mapsto x_j)$ ($x_0 = 0, x_{j+1} = h(x_j)$). Case 2 replaces $v$ by $C^q(Y)$ ($q \ge 1$) where $Y$ is empty ($\llbracket Y \rrbracket = 0 = x_0 \prec_0 x_1$) or a strict proper prefix of $C(\emptyset)$ (again forced by $P[r] = \texttt{O}$ when $r > 0$, so $\llbracket Y \rrbracket \prec_0 x_1$ by Lemma 3.3), whence $\llbracket C^q(Y) \rrbracket = h^q(\llbracket Y \rrbracket) \prec_0 h^q(x_1) = x_{q+1} \prec_0 \llbracket v \rrbracket$.
- **Upward Propagation:** Every enclosing node along the rightmost spine applies $\alpha + \bullet$, $\Omega_1 \cdot \omega^\bullet$, or $D_0(\bullet)$, all strictly preserving $\triangleleft_1$ by Lemma 3.1, so $\llbracket w' \rrbracket \prec_0 \llbracket w \rrbracket$.
- **Blank-Tape Halting of `BB42_BHO_TNF`:** From `0^∞` at `A@0`, `BB42_BHO_TNF` deterministically reaches Turn 0 (`step 508`, Lean-certified by `bb42_boot_to_turn0`) in $\mathcal{C}^*(\mathrm{enc}(\texttt{([[[[[[}), 1; \{2,5,8,11,14,18\}) \subset \mathcal{C}^*(\mathcal{W} \times \mathbb{Z}_{\ge 1})$. By Theorem 1(1,4) and the Lean-certified 51-window / 43-fused-window bisimulation (`bb42_sim_all_avoiding`, `bb42_fused43_avoiding`), every subsequent macro turn matches $\Phi$ with zero `E1`/boot re-entry, so by well-foundedness of $(\mathcal{T}_0, \prec_0)$ (provable in $\mathrm{ID}_1$), `BB42_BHO_TNF` unconditionally halts. $\blacksquare$

### 3.3 Theorem 2B: Sorted-Children Canonical Buchholz `OT` Closure

**Theorem 2B (Sorted-Children `OT` Closure).**
*The class of sorted-children canonical `OT` forests (every node and root forest has non-increasing child ordinals $\mathrm{ord}_\psi(c_1) \ge \cdots \ge \mathrm{ord}_\psi(c_k)$ and $\mathrm{ord}_\psi \in \mathrm{OT}$) is strictly closed under $\Phi(w, n)$ for all $n + e \ge 1$ (including all run-length prefixes and `OO -> O` truncations), with strict descent $\mathrm{ord}_\psi(w') <_{\mathrm{OT}} \mathrm{ord}_\psi(w)$.*

*Proof.* First prove by structural induction on encoding length that for every sorted-children `OT` forest $F = (c_1, \dots, c_k)$ ($c_1 \ge \cdots \ge c_k$) and every non-empty proper run-length prefix $F'$ of $F$: *(a)* $F'$ is sorted-children `OT` with $\mathrm{ord}_\psi(F') < \mathrm{ord}_\psi(F)$, and *(b)* no $\gamma \in G_0(F')$ satisfies $\mathrm{ord}_\psi(F') \le \gamma < \mathrm{ord}_\psi(F)$. Cutting root `OO` $\to$ `O` replaces $\psi_1(\delta) \ge \Omega_1$ by $\psi_0(0) = 1 < \Omega_1$ with $G_0(1) = \emptyset$. Otherwise $F' = (c_1, \dots, c_j, c'_{j+1})$ where $c'_{j+1}$ is empty ($0$) or a non-empty proper prefix of $c_{j+1}$ (so by IH $c'_{j+1}$ is sorted-`OT` with $c'_{j+1} < c_{j+1} \le c_j$, preserving sortedness and $\mathrm{ord}_\psi(F') < \mathrm{ord}_\psi(F)$). Suppose for contradiction that some $\gamma \in G_0(F')$ satisfies $\mathrm{ord}_\psi(F') \le \gamma < \mathrm{ord}_\psi(F)$, and write $\gamma = \tau_1 + \cdots + \tau_p$ in Cantor normal form ($\tau_1 \ge \cdots \ge \tau_p$, each a single $\psi_\nu$-term). Because each $c_r$ is additively principal and $c_1 \ge \cdots \ge c_k$: $\tau_1 > c_1 \implies \tau_1 \ge c_1 \cdot \omega > \mathrm{ord}_\psi(F)$ and $\tau_1 < c_1 \implies \gamma < c_1 \le \mathrm{ord}_\psi(F')$; inductively $\tau_1 = c_1, \dots, \tau_j = c_j$. Hence $\gamma$ cannot belong to $G_0(c_i)$ for any $i \le j$ (as $\tau_i = c_i$ would appear inside a strict subterm $\gamma$ of $c_i$, impossible by finite term size). Therefore $c'_{j+1} \neq 0$ and $\gamma \in G_0(c'_{j+1})$, forcing $c'_{j+1} \le \tau_{j+1} + \cdots + \tau_p < c_{j+1} + \cdots + c_k < c_{j+1} \cdot \omega$, and since $c'_{j+1}$ has strictly smaller encoding length than $c_{j+1}$, $\tau_{j+1} \neq c_{j+1}$, whence $c'_{j+1} \le \tau_{j+1} < c_{j+1}$. Thus $c'_{j+1} = \psi_\nu(\beta')$, $\tau_{j+1} = \psi_\nu(\eta)$, $c_{j+1} = \psi_\nu(\beta)$ share the same index $\nu \in \{0, 1\}$ and strict monotonicity of $\psi_\nu$ on `OT` gives $\beta' \le \eta < \beta$ with $\eta \in G_0(\beta')$, contradicting IH *(b)* for $(\beta, \beta')$. Applying *(a)*–*(b)* to the children of every enclosing $\psi_\mu$ shows $G_\mu(\alpha') < \alpha'$ whenever $G_\mu(\alpha) < \alpha$ (since any $\gamma \in G_\mu(\alpha') \subseteq G_0(\alpha')$ satisfies $\gamma < \alpha$, and *(b)* excludes $\alpha' \le \gamma < \alpha$), proving prefix closure of sorted-children `OT`. Now inspect the three $n + e \ge 1$ cases of $\Phi$:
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
  - $T_4 \dots T_{10}$: closed trees descending from $\varepsilon_{\omega^{\varepsilon_0 \cdot \omega^{\omega^{\omega+2}+1}+1}} \cdot \omega^{\omega+1}$ through $\varepsilon_{\omega^{\omega^{\omega+2}+1}}$, $\varepsilon_{\omega^{\omega^2+1}}$, $\varepsilon_\omega$, $\varepsilon_1$, $\varepsilon_0 \cdot \omega^{\omega^{\omega+2}}$, to $T_{10} = \texttt{([} = \varepsilon_0$ ($L=7$);
  - $T_{11} \dots T_{14}$: closed trees $\omega^{\omega^{\omega^{\omega^{\omega+2}+1}+1}}$, $\omega^{\omega^{\omega+2}}$, $\omega^{\omega^2}$, and $T_{14} = \texttt{((())(} = \omega^{\omega+1}$ ($L=12$);
  - $T_{15}, T_{16} = \texttt{(()(}$ ($\omega^2$); $T_{17} \dots T_{20} = \texttt{((}$ ($\omega$); $T_{21}, T_{22}, T_{23} = \texttt{(}$ ($1$). $\blacksquare$

---

## 5. Theorem 4: Girard-Safe Fast-Growing Hierarchy Dominance of `BPSS_H15_s1`

Let $H(w, n)$ denote the exact macro-TM halting `#`-count of `BPSS_H15_s1` from $\mathcal{C}^*(w, n)$ (well-defined by Theorems 1 and 2A; on `BB42_BHO_TNF`, $\Sigma = 2 H(w, n) + 2$). We prove all lower bounds for the stronger shifted Fast-Growing Hierarchy
$$F_0(x) = x + 1, \qquad F_{\alpha + 1}(x) = F_\alpha^{x + 1}(x), \qquad F_\lambda(x) = F_{\lambda[x]}(x),$$
equipped with **Buchholz's (1987) explicit fundamental sequences** on $\mathrm{OT} \cap \Omega_1$ (defined below), which automatically implies the same bounds for Wainer's standard Fast-Growing Hierarchy ($f_0(x) = x + 1$, $f_{\alpha+1}(x) = f_\alpha^x(x)$, $f_\lambda(x) = f_{\lambda[x]}(x)$), since $F_\alpha(x) \ge f_\alpha(x)$ for all $\alpha$ and all $x \ge 1$.

**Definition 5.0 (Buchholz's Standard Fundamental Sequences & Step-Down Properties on $\mathrm{OT}$).**
For $\alpha \in \mathrm{OT}$ written in unique descending Cantor/Buchholz normal form, define its cofinality type $\mathrm{dom}(\alpha) \in \{0, 1, \omega, \Omega_1\}$ and fundamental sequence $\alpha[x]$ ($x \in \mathbb{N}$ when $\mathrm{dom}(\alpha) = \omega$; $x \in \mathrm{OT} \cap \Omega_1$ when $\mathrm{dom}(\alpha) = \Omega_1$):
- $\mathrm{dom}(0) = 0$; $\mathrm{dom}(\gamma + 1) = 1$; for $\gamma > 0$ and limit $\lambda$, $(\gamma + \lambda)[x] := \gamma + (\lambda[x])$;
- $\psi_0(\gamma + 1)[n] := \psi_0(\gamma) \cdot n$ and $\psi_1(\gamma + 1)[n] := \psi_1(\gamma) \cdot n$ ($n \in \mathbb{N}$);
- $\psi_\mu(\delta)[x] := \psi_\mu(\delta[x])$ whenever $\mathrm{dom}(\delta) = \omega$ ($\mu \in \{0, 1\}$) or $\mathrm{dom}(\delta) = \Omega_1$ and $\mu = 1$;
- $\psi_1(0)[x] := x$ (for $x \in \mathrm{OT} \cap \Omega_1$);
- whenever $\mathrm{dom}(\delta) = \Omega_1$, $\mathrm{dom}(\psi_0(\delta)) = \omega$ with $\psi_0(\delta)[0] := \psi_0(\delta[0])$ and $\psi_0(\delta)[n + 1] := \psi_0(\delta[\psi_0(\delta)[n]])$.

Let $\preceq_m$ ($m \ge 1$) be the reflexive-transitive step-down relation generated by $\gamma \prec_m \gamma + 1$ and $\lambda[m] \prec_m \lambda$ (and $\prec_m$ its irreflexive part). By Buchholz (1987, §3), this system satisfies the Bachmann step-down property $\lambda[n] \prec_1 \lambda[n+1]$ and $\lambda[n] + 1 \preceq_{n+1} \lambda[n+1]$ for all limit $\lambda \in \mathrm{OT} \cap \Omega_1$ and $n \ge 1$. Consequently:
1. $F_\alpha$ is strictly increasing in $x$ for every $\alpha \in \mathrm{OT} \cap \Omega_1$, and $\beta \prec_x \alpha \implies F_\beta(x) < F_\alpha(x)$ (and $\beta \preceq_z \alpha$ for all $z \ge x \implies F_{\beta+1}(x) \le F_{\alpha+1}(x)$);
2. For every $\alpha \in \mathrm{OT} \cap \Omega_1$ with $\alpha \ge 3$ and every $v \ge 3$, $3 \preceq_v \alpha$, hence $F_\alpha(v) \ge F_3(v)$, and the **Universal Step-Up Inequality** holds for **both successor and limit** $\alpha \ge 3$:
   $$F_\alpha(v + 1) \;\ge\; F_2\bigl(F_\alpha(v)\bigr) \qquad (\forall \alpha \ge 3,\; \forall v \ge 3).$$
   *(Proof of Universal Step-Up: if $\alpha = \beta + 1$ with $\beta \ge 2$, then $F_{\beta+1}(v+1) = F_\beta^{v+2}(v+1) > F_\beta(F_\beta^{v+1}(v)) = F_\beta(F_\alpha(v)) \ge F_2(F_\alpha(v))$ for all $v \ge 1$; if $\alpha = \lambda$ is a limit, then $\lambda[v] + 1 \preceq_{v+1} \lambda[v+1]$ and $3 \preceq_v \lambda[v]$ for all $v \ge 3$, so $F_\lambda(v+1) = F_{\lambda[v+1]}(v+1) \ge F_{\lambda[v]+1}(v+1) = F_{\lambda[v]}^{v+2}(v+1) > F_{\lambda[v]}(F_{\lambda[v]}(v)) = F_{\lambda[v]}(F_\lambda(v)) \ge F_3(F_\lambda(v)) > F_2(F_\lambda(v))$.)*

### 5.1 Span Lower Bound, Exact Forest Composition, & Universal Left-Prefix Preservation

**Lemma 4.1 (Span Lower Bound, Exact Forest Composition, & Context-Uniform Evaluation).**
1. *For every $w \in \mathcal{W}$ and $n \ge 0$, $H(w, n) \ge n + |w| - 1$.*
2. *For every $w_{\text{core}} = \mathrm{enc}(S)$ and $n, e \ge 0$ with $k = n + e \ge 1$, $H(w_{\text{core}} \cdot \texttt{C}^e, n) = H(w_{\text{core}}, k)$ depends solely on $k$.* (Write $H(S, k) := H(\mathrm{enc}(S), k)$; moreover, if $S$ ends in $(a_r \ge 1, b_r = 0)$, Case 1-zero gives $H(S, 0) = H(\mathrm{enc}(S)\cdot\texttt{C}, 1) = H(S, 2)$.)
3. *(Exact Forest Composition): For any valid forests $S_1, S_2$ (let $d_1 := a_{\text{last}}(S_1)$ be the depth of the last node of $S_1$) and any $k \ge 1$, $\mathrm{enc}(S_1 \frown S_2) = \mathrm{enc}(S_1) \cdot \texttt{C}^{d_1 + 2} \cdot \mathrm{enc}(S_2)$ and:*
   $$H\bigl(S_1 \frown S_2,\; k\bigr) \;=\; H\bigl(S_1,\; H(S_2, k) + d_1 + 3\bigr).$$
4. *(Universal Left-Prefix Preservation & Context-Uniform $H_{U, d}$): Let $U \in \mathcal{W}$ be any non-empty core word ending at a node of depth $d_U \ge 0$, and let $U \cdot V \in \mathcal{W}$ be any extension with $V$ starting with `C`s and containing at least one `O`. Starting from $(U \cdot V, k)$ ($k \ge 1$), `BPSS_H15_s1` never modifies any cell of $U$ (except harmless dormant-`#` healing/clearing) before reaching a unique first turn $t^*$ at which the word equals $U \cdot \texttt{C}^{e^*}$ with fuel $n^*$. Setting $E_U(V, k) := n^* + e^*$, we have:*
   $$H(U \cdot V,\; k) \;=\; H\bigl(U,\; E_U(V, k)\bigr) \qquad\text{and}\qquad E_U(V, k) \;\ge\; |V| + k.$$
   *In particular, whenever $V = \texttt{C}^{d_U - d + 2} \cdot \mathrm{enc}(T)$ appends a `0`-rooted forest $T$ at depth $d \in [0, d_U + 1]$ (write $U \oplus_d T := U \cdot V$, allowing $U = \emptyset$ at $d = 0$), define the normalized exit count*
   $$H_{U, d}(T,\; k) \;:=\; \begin{cases} H(T, k) & \text{if } d = 0,\; U = \emptyset, \\ E_U(V, k) - (d_U - d + 3) & \text{if } U \neq \emptyset. \end{cases}$$
   *Then for every valid context $(U, d)$ ($d \ge 0$), every `0`-rooted forests $T, T_1, T_2$, and every $k \ge 1$:*
   - *(a) Span Lower Bound:* $H_{U, d}(T, k) \ge k + |\mathrm{enc}(T)| - 1$;
   - *(b) Exact Depth-$d$ Composition:* $H_{U, d}(T_1 \frown_d T_2, k) = H_{U, d}\bigl(T_1,\; H_{U \oplus_d T_1, d}(T_2, k) + d(T_1) + 3\bigr)$;
   - *(c) Base Node `()` at Depth $d$:* $H_{U, 0}(\texttt{()}, k) = k$, while for every $d \ge 1$, $H_{U, d}(\texttt{()}, k) \ge k + 1$.

*Proof.* (1) By Theorem 1, $S(w', n') \ge S(w, n)$ on every non-halting turn, and Case HALT outputs $S_{\text{halt}} - 1 \ge n + |w| - 1$. (2) In Definition 2.1, every non-degenerate case depends on $(e, n)$ strictly through $k = n + e$. (3) Special case of (4) at $d = 0$, since at $d = 0$ no node of $S_2$ has an ancestor in $S_1$, so $E_{S_1}(\texttt{C}^{d_1+2}\mathrm{enc}(S_2), k) = H(S_2, k) + d_1 + 3$. (4) In every non-halting turn of Theorem 1: Case 0 deletes only the rightmost `O`; Case 1 ($k \ge 1$) produces $w' = A_0 \cdot P^\infty[0..s^*+M-1]$ with $s^* \ge 1$, preserving $w_{\text{core}}[:-1]$ verbatim; Case 2 has $s^* \ge 2$, preserving $w_{\text{core}}[:-2]$ verbatim; Case 1-zero produces $w \cdot \texttt{C}$. Hence no cell strictly left of the popped leaf is ever modified, so $U$ remains an exact prefix until the first turn $t^*$ where all `O`s right of $U$ have been popped (finite by Theorem 2A). By (2), $H(U \cdot V, k) = H(U \cdot \texttt{C}^{e^*}, n^*) = H(U, E_U(V, k))$; by $\Delta S \ge 0$, $|U| + E_U(V, k) = S(w_{t^*}, n_{t^*}) \ge S(U \cdot V, k) = |U| + |V| + k \implies E_U(V, k) \ge |V| + k$. For $V = \texttt{C}^{d_U - d + 2} \cdot \mathrm{enc}(T)$:
- *(a)* $H_{U, d}(T, k) = E_U(V, k) - (d_U - d + 3) \ge (d_U - d + 2 + |\mathrm{enc}(T)| + k) - (d_U - d + 3) = k + |\mathrm{enc}(T)| - 1$.
- *(b)* Writing $U' := U \oplus_d T_1$, $d_{U'} = d + d(T_1)$, so $d_{U'} - d + 3 = d(T_1) + 3$, giving $E_{U'}(T_2, k) = H_{U', d}(T_2, k) + d(T_1) + 3$, which enters $U \oplus_d T_1$ verbatim at the unique first return to $U'$.
- *(c)* At $d = 0$, $H_{U, 0}(\texttt{()}, k) = k$. At $d \ge 1$, popping depth-$d$ `()` executes Case 1 with parent $p$ at depth $d - 1$, yielding $U \cdot \texttt{C}^{d_U - d + 3} \cdot \rho$ at $n' = 1$ with $|\rho| = s^*(k) \ge k$. By Span Monotonicity back to $U$, $E_U(\texttt{C}^{d_U-d+2}\texttt{O}, k) \ge (d_U - d + 3) + s^*(k) + 1 \ge k + d_U - d + 4$, so $H_{U, d}(\texttt{()}, k) \ge k + 1$. $\square$

For any single root tree $T$, define its **closed encoding length** $L(T) := |\mathrm{enc}(T)| + d(T) + 2$, where $d(T) := a_{\text{last}}(T)$, so that $\mathrm{enc}(T^q) = (\mathrm{enc}(T) \cdot \texttt{C}^{d(T)+2})^{q-1} \cdot \mathrm{enc}(T)$ has period $L(T)$.

### 5.2 Exact Base Identities ($1, \omega, \omega^2$), Exponential $\omega^3$, and $F_2 / F_3$ Dominance at $\omega^4$

Let $W_m := [(0,0)] \frown [(1,0)]^m$ represent $\omega^m$ ($m \ge 1$; explicitly $\mathrm{enc}(W_m) = \texttt{OC}\cdot(\texttt{OCC})^{m-1}\cdot\texttt{O}$ has $|\mathrm{enc}(W_m)| = 3m$, $d(W_m) = 1$, and closed pattern $\mathrm{cl}(W_m) = \mathrm{enc}(W_m)\cdot\texttt{CCC}$ of length $L(W_m) = 3m + 3$, e.g. $\mathrm{cl}(W_1) = \texttt{OCOCCC}$ of length $6$ and $\mathrm{cl}(W_2) = \texttt{OCOCCOCCC}$ of length $9$).

**Lemma 4.2 (Exact Closed Forms at $1, \omega, \omega^2$ & Depth-$\ge 1$ Slope Boost — Defeating Girard's $c = 1$ Obstruction).**
*For every valid context $(U, d)$ ($d \ge 0$) and every $k \ge 1$:*
1. $H(\texttt{O}, k) = k$, and $H_{U, d}(\texttt{O}, k) \ge k + \mathbb{1}[d \ge 1]$.
2. At $d = 0$, $H(W_1, k) = H(\texttt{OCO}, k) = 3\lceil k / 3 \rceil + 3$, and $T_1(x) := H(W_1, x) + 4 = 3\lceil x / 3 \rceil + 7 \equiv 1 \pmod 3$ satisfies $T_1^q(x) = 3\lceil x / 3 \rceil + 9 q - 2$ for all $q \ge 1$. Moreover, **at every depth $d \ge 1$**, $W_1$ already achieves strict linear slope $4/3 > 1$:
   $$H_{U, d}(W_1,\; k) \;\ge\; 4\Bigl\lceil \frac{k}{3} \Bigr\rceil + 4 \;\ge\; \frac{4}{3} k + 4 \qquad (\forall d \ge 1,\; \forall k \ge 1),$$
   whence $H_{U, d}(W_1, x) + 4 \ge x + 9$ for all $d \ge 1, x \ge 1$.
3. **Exact Identity at $\omega^2$ ($W_2 = \texttt{OCOCCO}$):** At $d = 0$, $H(W_2, k) = 9\lfloor (k + 3)/6 \rfloor + 9$, and uniformly for every $(U, d)$ ($d \ge 0$):
   $$H_{U, d}(W_2,\; k) \;\ge\; 9\Bigl\lfloor \frac{k + 3}{6} \Bigr\rfloor + 9 \;\ge\; \frac{3}{2} k + 6, \qquad T_2^{(U, d)}(x) := H_{U, d}(W_2, x) + 4 \;\ge\; 9\Bigl\lfloor \frac{x + 3}{6} \Bigr\rfloor + 13 \;\ge\; \frac{3}{2} x + 10.$$

*Proof.*
(1) Lemma 4.1(4c).
(2) On `OCO` at depth $d \ge 0$, Case 1 has $P = \texttt{OCC}$ ($M = 3$) and $m_{\text{copy}} = k - 1$, producing $q = \lceil k/3 \rceil + 1$ copies of depth-$d$ `()` at $k' = 3$. At $d = 0$, every subsequent turn is Case 0/HALT (conserving $S$), giving $H(W_1, k) = 3q = 3\lceil k/3 \rceil + 3$ and $T_1(3j+1) = (3j+1) + 9 \implies T_1^q(x) = 3\lceil x/3 \rceil + 9q - 2$. At $d \ge 1$, Lemma 4.1(4b, 4c) implies each of the rightmost $q - 1$ copies of `()` adds $\ge +4$ to entering fuel ($y \mapsto H_{U', d}(\texttt{()}, y) + 3 \ge y + 4$), feeding $y_{q-1} \ge 3 + 4(q - 1) = 4q - 1$ into the leftmost `()`, which exits with $H_{U, d}(W_1, k) \ge y_{q-1} + 1 \ge 4q = 4\lceil k/3 \rceil + 4 \ge \frac{4}{3} k + 4$; in particular $H_{U, d}(W_1, x) + 4 \ge 4\lceil x/3 \rceil + 8 \ge x + 9$ for all $x \ge 1$.
(3) On `OCOCCO` at depth $d \ge 0$, Case 1 has $P = \texttt{OCOCCC}$ ($M = 6$, `O` at $\{0, 2\} \bmod 6$), yielding $q = \lfloor (k+3)/6 \rfloor + 1$ copies of $W_1$ at depth $d$ plus remainder $r \in \{0, 2\}$. Both $r = 0$ (Copy $q$ enters at $4$) and $r = 2$ (trailing `OC` returns $\ge 2$, feeding $\ge 6$ into Copy $q$) yield $\ge 13$ exiting Copy $q$; each remaining $q - 1$ copy of $W_1$ adds $+9$ (at $d = 0$, exact via $T_1(9j+4) = 9(j+1)+4$; at $d \ge 1$, via $H_{U, d}(W_1, x) + 4 \ge x + 9$), giving $H_{U, d}(W_2, k) \ge 9q = 9\lfloor (k+3)/6 \rfloor + 9 \ge \frac{3}{2} k + 6$ (exact equality at $d = 0$). $\square$

**Lemma 4.3 (Exponential Growth at $\omega^3$ and Context-Uniform $F_2 / F_3$ Dominance + Strong Super-Span at $\omega^4$).**
*Let $T_3^{(U, d)}(x) := H_{U, d}(W_3, x) + 4$ (abbreviated $T_3$ at $d = 0$). Uniformly for every valid context $(U, d)$ ($d \ge 0$):*
1. *For every $k \ge 1$, $H_{U, d}(W_3, k) \ge 42 \cdot (3/2)^{\lfloor (k+3)/9 \rfloor} - 24$ and $T_3^{(U, d)}(k) \ge 42 \cdot (3/2)^{\lfloor (k+3)/9 \rfloor} - 20$.*
2. *$T_3^{(U, d)}(1) \ge 22$, $(T_3^{(U, d)})^2(1) \ge 103 > 100$, $(T_3^{(U, d)})^3(1) \ge 4{,}909$ (all exact equalities at $d = 0$), and for every $x \ge 100$, $T_3^{(U, d)}(T_3^{(U, d)}(x)) > 2^{x+1}(x+1) - 1 = F_2(x)$.*
3. *(Base $\alpha = 3$, $W_4$ with $|W_4| = \omega^4 = \omega^{1+3}$, $L(W_4) = 15$): For all $x \ge 0$ and all $k \ge 48 x + 48$ (in particular for all $x \ge 1$ and $k \ge 8 L(W_4) x = 120 x$), $H_{U, d}(W_4, k) > F_3(x)$. Moreover, Strong Super-Span Growth holds for all $k \ge 1$:*
   $$H_{U, d}(W_4,\; k) + 4 \;\ge\; \frac{4}{3} k + \frac{4}{3} L(W_4) \;=\; \frac{4}{3} k + 20.$$

*Proof.*
(1) Inducting $T_2^{(U, d)}(x) \ge \frac{3}{2} x + 10$ gives $(T_2^{(U, d)})^m(x) \ge (3/2)^m (x + 20) - 20$. On $W_3 = \texttt{OCOCCOCCO}$, Case 1 has $P = \texttt{OCOCCOCCC}$ ($M = 9$, `O` at $\{0, 2, 5\} \bmod 9$), whence $\lfloor s^*/9 \rfloor = \lfloor (k+3)/9 \rfloor$ for all $k \ge 1$. Let $q = \lfloor (k+3)/9 \rfloor + 1$: in all three remainder cases $r \in \{0, 2, 5\}$, Copy $q$ receives $\ge 4, 6, 10$ respectively, exiting with $\ge 22$ (or $\ge 31$ for $r = 5$) by Lemma 4.2(3), and $q - 1$ applications of $T_2^{(U, d)}$ yield $H_{U, d}(W_3, k) \ge 42(3/2)^{q-1} - 24$.
(2) Applying the monotone lower bound $T_2^{(U, d)}(x) \ge 9\lfloor (x+3)/6 \rfloor + 13$ directly at $k = 1$ ($q=1, r=2 \implies T_2(6) \ge 22$), $k = 22$ ($q=3, r=5 \implies T_2^2(T_2(10)) \ge T_2^2(31) \ge T_2(58) \ge 103 > 100$), and $k = 103$ ($q = 12, r = 5 \implies T_2^{11}(31) \ge 4{,}909$) gives the three concrete thresholds uniformly across all $(U, d)$ (exact at $d = 0$). For $x \ge 100$, $42(3/2)^{\lfloor (x+3)/9 \rfloor} - 20 > 20 x$ (at $x = 100$: $3{,}612.9 > 2{,}000$, and $(3/2)^{1/9} > 1.046$), whence $T_3^{(U, d)}(T_3^{(U, d)}(x)) \ge 42(3/2)^{\lfloor (20x+3)/9 \rfloor} - 20 \ge 42(9/4)^x - 20 > 2^{x+1}(x+1) - 1 = F_2(x)$ (at $x = 100$: $42 \cdot 2.25^{100} > 6.9 \times 10^{36} \gg 2.56 \times 10^{32} = 2^{101}\cdot 101$).
(3) **Universal Reset-Absorption Inequality:** For every $\alpha \ge 0$, $c \ge 1$, and $x \ge 0$, since $F_\alpha$ is strictly increasing with $F_\alpha(y) \ge y + 1$, $F_\alpha^x(c) \ge c + x > x \implies F_{\alpha+1}(x) = F_\alpha^{x+1}(x) < F_\alpha^{2x+1}(c)$. On $W_4$ ($P = \mathrm{cl}(W_3)$, $M = 12$), $k \ge 48x + 48$ gives $q = \lfloor s^*/12 \rfloor + 1 \ge 4x + 5 = 2 + 2(2x + 1) + 1$ copies of $W_3$ at depth $d$; the first 2 copies lift fuel to $\ge 103 > 100$, and the remaining copies apply $(T_3^{(U, d)})^2 > F_2$ at least $2x+1$ times, giving $H_{U, d}(W_4, k) > F_2^{2x+1}(100) > F_3(x)$. For Strong Super-Span Growth: for $1 \le k \le 12$, direct evaluation via $T_2^{(U, d)}(x) \ge 9\lfloor (x+3)/6 \rfloor + 13$ gives $H_{U, d}(W_4, k) + 4 \ge 49 > \frac{4}{3}(12) + 20 = 36$; for $k \ge 12$, $q = \lfloor s^*/12 \rfloor + 1 \ge 2$ copies of $W_3$ satisfy $k \le s^* < 12 q$ and $H_{U, d}(W_4, k) + 4 \ge (T_3^{(U, d)})^q(1) \ge 103$ ($q=2$, $\frac{4}{3}(24)+20 = 52$), $4{,}909$ ($q=3$), and inductively $(T_3^{(U, d)})^q(1) > 16 q + 20 > \frac{4}{3} k + 20$ for all $q \ge 2$. $\square$

### 5.3 Uniform-Constant ($C = 8$) Successor Amplification, Elementary $\omega$-Peel, & Universal Strong Super-Span

**Lemma 4.4 (Uniform-Constant $C = 8$ Successor Amplification Lemma for ALL $\alpha \ge 3$, Successor & Limit).**
*Suppose a canonical sorted-`OT` tree $T_\alpha$ ($\alpha \in \mathrm{OT} \cap \Omega_1$, $\alpha \ge 3$, closed length $L := L(T_\alpha) \ge 9$, last depth $d_\alpha \ge 1$) satisfies, uniformly across all valid contexts $(U, d)$ ($d \ge 0$):*
- *(i) $\forall x \ge 4,\; \forall k \ge 8 L x \implies H_{U, d}(T_\alpha, k) > F_\alpha(x)$,*
- *(ii) $\forall k \ge 1,\; H_{U, d}(T_\alpha, k) + d_\alpha + 3 \ge \frac{4}{3} k + \frac{4}{3} L$,*
- *(iii) $2^{F_\alpha(3)} > 8 L$.*

*Let $T_{\alpha+1}$ be formed by appending a depth-1 `()` child inside the root of $T_\alpha$ (so $d_{\alpha+1} = 1$, $P = \mathrm{cl}(T_\alpha)$ has length $L$, and $L(T_{\alpha+1}) = L + 3$). Then $T_{\alpha+1}$ satisfies (i), (ii), and (iii) with the exact same universal constant $C = 8$.*

*Proof.*
- **(iii):** Since $\alpha \ge 3$, $F_\alpha(3) \ge F_3(3) \gg 24$ and $F_\alpha(y) \ge y + 1$, so $F_{\alpha+1}(3) = F_\alpha^4(3) > F_\alpha(3) + 24$, whence $2^{F_{\alpha+1}(3)} > 2^{F_\alpha(3) + 24} > 8 L + 24 = 8(L + 3)$.
- **(ii):** Fix any $(U, d)$ and $k \ge 1$. Turn 1 on $U \oplus_d T_{\alpha+1}$ has $P = \mathrm{cl}(T_\alpha)$ (length $L$) and $s^* \ge k$. Split on $s^* < L$ vs $s^* \ge L$:
  - *If $s^* < L$:* Turn 1 yields $T_\alpha \frown_d \rho$ with $|\rho| = s^* \ge k$. By Lemma 4.1(4a, 4b), $\rho$ returns $H_{U', d}(\rho, 1) \ge s^* \ge k$, feeding $y = H_{U', d}(\rho, 1) + d_\alpha + 3 \ge k + d_\alpha + 3$ into $T_\alpha$. Applying (ii) for $T_\alpha$ (keeping the exact $d_\alpha + 3$ shift):
    $$H_{U, d}(T_{\alpha+1}, k) + 4 \;=\; \bigl(H_{U, d}(T_\alpha, y) + d_\alpha + 3\bigr) + 4 - (d_\alpha + 3) \;\ge\; \frac{4}{3} y + \frac{4}{3} L + 4 - (d_\alpha + 3)$$
    $$\ge\; \frac{4}{3} k + \frac{1}{3}(d_\alpha + 3) + 4 + \frac{4}{3} L \;>\; \frac{4}{3} k + \frac{4}{3}(L + 3).$$
  - *If $s^* \ge L$:* Turn 1 yields $q = \lfloor s^*/L \rfloor + 1 \ge 2$ complete copies of $T_\alpha$ at depth $d$ plus remainder $\rho$ of length $r = s^* \bmod L$ ($q L + r = s^* + L \ge k + L$). By Lemma 4.1(4a, 4b), Copy $q$ enters at $y_0 \ge r + d_\alpha + 3$. Iterating $z \mapsto H_{U', d}(T_\alpha, z) + d_\alpha + 3 \ge \frac{4}{3} z + \frac{4}{3} L$ across all $q$ copies and subtracting $(d_\alpha + 3) - 4$ at Copy 1 yields:
    $$H_{U, d}(T_{\alpha+1}, k) + 4 \;\ge\; \Bigl(\frac{4}{3}\Bigr)^q (r + d_\alpha + 3) + 4 L \Bigl(\Bigl(\frac{4}{3}\Bigr)^q - 1\Bigr) + 4 - (d_\alpha + 3).$$
    Since $q \ge 2 \implies (4/3)^q > 4/3$ and $4((4/3)^q - 1) > \frac{4}{3} q$ (at $q = 2$: $28/9 > 24/9$; grows exponentially vs linear), this exceeds $\frac{4}{3} r + \frac{4}{3} q L + 4 \ge \frac{4}{3}(k + L) + 4 = \frac{4}{3} k + \frac{4}{3}(L + 3)$.
- **(i):** Fix $x \ge 4$ and $k \ge 8(L + 3) x > 8 L x$. Turn 1 yields $q = \lfloor s^*/L \rfloor + 1 \ge 8 x + 1$ complete copies of $T_\alpha$ at depth $d$. By (ii) (even using only the additive $+ \frac{4}{3} L$ per copy), the rightmost **24** copies lift entering fuel from $\ge 1$ to $y_{24} \ge 1 + 24 \cdot \frac{4}{3} L = 32 L + 1 > 8 L \cdot 4$. By (iii), for every $z \ge F_\alpha(3)$ we have $F_2(z) = 2^{z+1}(z+1) - 1 > 2^z(z+1) \ge 2^{F_\alpha(3)}(z+1) > 8 L (z + 1)$. Using the Universal Step-Up Inequality $F_\alpha(v + 1) \ge F_2(F_\alpha(v))$ (Definition 5.0(2), valid for **both** successor and limit $\alpha \ge 3$ and all $v \ge 3$), induction on $j \ge 0$ shows Copy $24 + j + 1$ enters at $> 8 L (F_\alpha^j(3) + 1)$ (with $F_\alpha^j(3) + 1 \ge 4$) and exits at:
  $$y_{24 + j + 1} \;>\; F_\alpha\bigl(F_\alpha^j(3) + 1\bigr) \;\ge\; F_2\bigl(F_\alpha^{j+1}(3)\bigr) \;>\; 8 L\bigl(F_\alpha^{j+1}(3) + 1\bigr).$$
  Because $x \ge 4 \implies q - 24 \ge 8 x - 23 \ge 2 x + 1$, the remaining copies yield $H_{U, d}(T_{\alpha+1}, k) > F_\alpha^{2x+1}(3) > F_\alpha^{x+1}(x) = F_{\alpha+1}(x)$ by Reset-Absorption. $\square$

*(Base $W_4$ satisfies (i)–(iii) with $L = 15$ since $2^{F_3(3)} \ggg 120 = 8 L$, so Lemma 4.4 yields (i)–(iii) for every $W_{m+1}$ with $m \ge 3$, $|W_{m+1}| = \omega^{m+1} = \omega^{1+m}$, $L(W_{m+1}) = 3m + 6$.)*

**Lemma 4.5 (Exact Elementary Proof at $\omega$ — Zero-Gap Limit Step on $T_\omega = \texttt{(((}$).**
*For $T_\omega = \texttt{(((} = \texttt{OCOCO}$ ($|T_\omega| = \omega^\omega = \omega^{1+\omega}$, $d = 2, L(T_\omega) = 9$), uniformly for every valid context $(U, d)$ ($d \ge 0$):*
1. *(Exact $W_m$ Peel Identity): For every $m \ge 2$ and every $y \in \{3, \dots, 3m - 1\}$, letting $j := \lfloor y / 3 \rfloor \in \{1, \dots, m - 1\}$,*
   $$H_{U, d}(W_m,\; y) \;=\; H_{U, d}\Bigl(W_{m-1},\; H_{U \oplus_d W_{m-1}, d}(W_j, 3) + 4\Bigr).$$
2. *For every $x \ge 1$ and $k \ge 72 x = 8 L(T_\omega) x$, $H_{U, d}(\texttt{(((}, k) > F_\omega(x)$; for every $k \ge 1$, Strong Super-Span Growth holds:*
   $$H_{U, d}(\texttt{(((},\; k) + 5 \;\ge\; \frac{4}{3} k + 12 \;=\; \frac{4}{3} k + \frac{4}{3} L(T_\omega);$$
   *and $2^{F_\omega(3)} = 2^{F_3(3)} \ggg 72 = 8 L(T_\omega)$.*

*Proof.*
(1) On $W_m$ at depth $d$, $P = \mathrm{cl}(W_{m-1})$ has length $3m$ and `O` positions $\{0, 2, 5, 8, \dots, 3m - 4\}$. For $y \in \{3j, 3j+1, 3j+2\}$ ($1 \le j \le m - 1$), $m_{\text{copy}} = y - 1$ forces $s^* = 3j + 2$, so $w' = P \cdot P[0..3j+1] = W_{m-1} \frown_d (W_j \cdot \texttt{CC})$ at $n' = 1$, and Lemma 4.1(4b) gives (1).
(2) Given $k \ge 72 x$ ($x \ge 1$), Turn 1 on `OCOCO` ($P = \texttt{OCC}$, $M = 3$) gives $W_q$ ($q = \lceil k/3 \rceil + 1 \ge 24 x + 1$) at $y_0 = 3$. Peel $W_q \to W_{q-1} \to \cdots \to W_{x+1}$ (exact $q - x - 1 \ge 23 x$ peels), tracking entering fuel $y_t$ at $W_{q - t}$:
- $y_0 = 3 \implies j = 1 \implies y_1 = H_{U_0, d}(W_1, 3) + 4 \ge 10$ (exact $10$ at $d = 0$; $\ge 12$ at $d \ge 1$);
- $y_1 \ge 10$: if $y_1 \in \{10, 11\}$, $j = 3 \implies y_2 \ge H_{U_1, d}(W_3, 3) + 4 \ge 31$; if $12 \le y_1 < 3(q-1)$, $j \ge 4 \implies y_2 \ge H_{U_1, d}(W_4, 3) + 4 \ge 49 > 31$; if $y_1 \ge 3(q-1)$, the $q' \ge 2$ branch below already yields $y_2 \ge \frac{4}{3} y_1$ and for $q - 1 \ge 4$ spawns $\ge 2$ copies of $W_{q-2}$ giving $y_2 > 31$;
- For every $t \ge 2$ (inductively $y_t \ge 31$, so $\lfloor y_t/3 \rfloor \ge 10 \ge 4$):
  - If $y_t < 3(q - t)$: by (1) and Lemma 4.4(ii) on $W_{\lfloor y_t/3 \rfloor}$, $y_{t+1} = H_{U_t, d}(W_{\lfloor y_t/3 \rfloor}, 3) + 4 \ge 4 + \frac{4}{3}(3\lfloor y_t/3 \rfloor + 3) = 4\lfloor y_t/3 \rfloor + 8 \ge \frac{4}{3} y_t + 4 > \frac{4}{3} y_t$.
  - If $y_t \ge 3(q - t)$: $W_{q-t}$ spawns $q' \ge 2$ copies of $W_{q-t-1}$ plus remainder $r$ ($q' L' + r \ge y_t + L'$); by Lemma 4.4(ii), the rightmost $q' - 1 \ge 1$ copies + remainder feed $y_{t+1} \ge \frac{4}{3}(q' - 1) L' + r + 4 \ge \frac{4}{3} y_t$ into Copy 1 of $W_{q-t-1}$.
Hence $y_t \ge 31 (4/3)^{t-2}$ for all $t \ge 2$. Arriving at $W_{x+1}$ ($|W_{x+1}| = \omega^{x+1}$, $L(W_{x+1}) = 3x + 6$) after $t^* := q - x - 1 \ge 23 x$ peels:
$$y_{t^*} \;\ge\; 31 \cdot \Bigl(\frac{4}{3}\Bigr)^{23 x - 2} \;>\; 24 x^2 + 48 x \;=\; 8\, L(W_{x+1}) \cdot x \qquad (\forall x \ge 1,\text{ at } x=1:\; 13{,}040 > 72).$$
Applying Lemma 4.3(3) ($x \le 3$: $H_{U,d}(W_{x+1}, y_{t^*}) > F_x(x)$ directly) and Lemma 4.4(i) ($x \ge 4$) to $W_{x+1}$ yields $H_{U, d}(\texttt{(((}, k) = H_{U, d}(W_{x+1}, y_{t^*}) > F_x(x) = F_\omega(x)$. For Strong Super-Span Growth: for $1 \le k \le 12$, direct evaluation via Lemmas 4.2–4.3 gives $H_{U, d}(\texttt{(((}, k) + 5 \ge 23$ ($k=1..3$), $32$ ($k=4..6$), $50$ ($k=7..9$), $167$ ($k=10..12$), all strictly exceeding $\frac{4}{3} k + 12 \le 28$; for $k \ge 13$, $q = \lceil k/3 \rceil + 1 \ge 6$ with $k \le 3(q - 1)$, and peeling down to $W_4$ yields $y_{q-4} \ge 31(4/3)^{q-6}$, whence Lemma 4.3(3) gives $H_{U, d}(W_4, y_{q-4}) + 5 > \frac{4}{3} \cdot 31 (4/3)^{q-6} + 20 \ge 4q + 8 = \frac{4}{3}(3(q-1)) + 12 \ge \frac{4}{3} k + 12$ for all $q \ge 6$. $\square$

### 5.4 Universal Strong Super-Span Theorem & Zero-Gap Full-BHO Dominance (Theorem 4)

**Lemma 4.6 (Universal Strong Super-Span Theorem for ALL Canonical Sorted-`OT` Trees $|T| \ge \omega^4$).**
*For every canonical sorted-`OT` single-root `{0,1}`-Buchholz tree $T$ with classical ordinal $|T| \ge \omega^4$, every valid context $(U, d)$ ($d \ge 0$), and every $k \ge 1$:*
$$H_{U, d}(T,\; k) + d(T) + 3 \;\ge\; \frac{4}{3} k + \frac{4}{3} L(T).$$

*Proof.* By transfinite induction on $|T| \in [\omega^4, \mathrm{BHO})$ (well-founded by Theorem 2A/2B). Let $S = [(a_0, b_0), \dots, (a_r, b_r)]$ be the PSS sequence of $T$ ($r \ge 1$, $a_r \ge 1$), let $U_1 := S[:-1]$ be the sorted-`OT` tree obtained by deleting leaf $r$ (strictly smaller in `OT` by Theorem 2B), and let $u_r := d(U_1) + 1 - a_r \ge 0$. Direct length accounting yields the exact universal identities:
- **Case 1 ($b_r = 0$):** $|\mathrm{enc}(T)| = |\mathrm{enc}(U_1)| + (u_r + 1) + 1$, so $L(T) = |\mathrm{enc}(T)| + a_r + 2 = |\mathrm{enc}(U_1)| + d(U_1) + 5 = L(U_1) + 3$ and $d(T) - d(U_1) = 1 - u_r$.
- **Case 2 ($b_r = 1$):** $|\mathrm{enc}(T)| = |\mathrm{enc}(U_1)| + (u_r + 1) + 2$, so $L(T) = L(U_1) + 4$ and $d(T) - d(U_1) = 1 - u_r$.

First observe that **only three** sorted-`OT` trees satisfy $|T| \ge \omega^4$ and $|U_1| < \omega^4$: since $|U_1| < \omega^4 \implies U_1 \in \{W_0, W_1, W_2, W_3\}$, appending a single node in sorted order produces only $W_4$ (from $W_3$), $T_\omega = \texttt{(((}$ (from $W_1$), and $T_{\varepsilon_0} = \texttt{([}$ (from $W_0$; any `[` child of a root containing `()` would violate sortedness). We check these three base cases:
- **$W_4$ and $T_\omega = \texttt{(((}$:** Lemmas 4.3(3) and 4.5(2).
- **$T_{\varepsilon_0} = \texttt{([}$ ($L = 7, d = 1$):** Turn 1 at $k \ge 1$ produces $\texttt{(}^q$ ($q = \lfloor (k+3)/2 \rfloor + 1 \ge 3$) at $k_q = 2$. For $k \in \{1, 2\}$ ($q = 3$), $H_{U, d}(\texttt{(((}, 2) + 4 \ge 22 > \frac{4}{3}(2 + 7) = 12$. For $k \ge 3$ ($q \ge 4$), group the innermost $q - 3$ layers of $\texttt{(}^q$ into $s := \lfloor (q - 3)/2 \rfloor$ nested depth-$\ge 1$ copies of $W_1 = \texttt{((}$ (plus one innermost depth-$\ge 1$ `()` if $q - 3$ is odd, lifting $k_q = 2$ to $\ge 3$). Unwinding each nested pair $W_1$ at depth $d' \ge 1$ via Lemma 4.1(4) and Lemma 4.2(2) ($d_{U'} - d' + 3 = 2$) transforms entering fuel via $y \mapsto H_{U', d'}(W_1, y) + 2 \ge \frac{4}{3} y + 6$. Arriving at $\texttt{(}^3 = \texttt{(((}$ with fuel $y_s \ge (2 + ((q-3) \bmod 2))(4/3)^s + 18((4/3)^s - 1)$ and applying Lemma 4.5(2) gives $H_{U, d}(\texttt{([}, k) + 4 = H_{U, d}(\texttt{(((}, y_s) + 4 \ge \frac{4}{3} y_s + 11 \ge \frac{4}{3} k + \frac{28}{3}$ for all $k \ge 3$ (checked directly for $q = 4..8$, and exponential in $k$ vs linear $\frac{4}{3} k + \frac{28}{3}$ for all $q \ge 9$).

For **every** other sorted-`OT` tree $T$ ($|U_1| \ge \omega^4$), Turn 1 on $(U \oplus_d T, k)$ produces $U \oplus_d (U_1 \cdot \texttt{C}^{u_r + 2 - b_r} \cdot \sigma)$ at $n' = 1$ with $|\sigma| = s^* \ge k + 2 b_r$ (since $s^* \ge k$ in Case 1 and $s^* \ge k + 2$ in Case 2). By Universal Left-Prefix Preservation (Lemma 4.1(4)) applied to $U \oplus_d U_1$, when $\sigma$ finishes returning to $U \oplus_d U_1$, the entering fuel into $U_1$ satisfies $k_1 \ge |\sigma| + (u_r + 2 - b_r) + 1 \ge k + u_r + 3 + b_r$. Applying the IH to $U_1$ (with $L(U_1) = L(T) - 3 - b_r$ and $d(T) - d(U_1) = 1 - u_r$):
$$H_{U, d}(T, k) + d(T) + 3 \;=\; \bigl(H_{U, d}(U_1, k_1) + d(U_1) + 3\bigr) + (1 - u_r)$$
$$\ge\; \frac{4}{3}(k + u_r + 3 + b_r) + \frac{4}{3}\bigl(L(T) - 3 - b_r\bigr) + (1 - u_r) \;=\; \frac{4}{3} k + \frac{4}{3} L(T) + \frac{1}{3} u_r + 1 \;>\; \frac{4}{3} k + \frac{4}{3} L(T). \qquad\square$$

**Theorem 4 (Girard-Safe Full-BHO Fast-Growing Dominance Theorem for `BPSS_H15_s1`).**
*For every canonical sorted-`OT` single-root `{0,1}`-Buchholz tree $T$ with classical ordinal $|T| = \omega^{1 + \alpha}$ ($3 \le \alpha < \mathrm{BHO} = \psi_0(\varepsilon_{\Omega_1 + 1})$, where $1 + \alpha = \alpha + 1$ for finite $\alpha < \omega$, $1 + \alpha = \alpha$ for infinite $\alpha \ge \omega$, and $\omega^\alpha = \alpha$ iff $\alpha$ is an epsilon number), equipped with Buchholz's standard fundamental sequences (Definition 5.0), uniformly across all valid contexts $(U, d)$ ($d \ge 0$):*
1. $H_{U, d}(T,\; k) \;>\; F_\alpha(x) \;\ge\; f_\alpha(x) \qquad (\forall x \ge 4,\; \forall k \ge 8\, L(T) \cdot x)$;
2. $H_{U, d}(T,\; k) + d(T) + 3 \;\ge\; \frac{4}{3} k + \frac{4}{3} L(T) \qquad (\forall k \ge 1)$;
3. $2^{F_\alpha(3)} \;>\; 8\, L(T)$.

*In particular, `BPSS_H15_s1` achieves genuine Girard-safe $F_\alpha$ (and standard Wainer $f_\alpha$) growth all the way to the Bachmann–Howard ordinal $\mathrm{BHO} = \psi_0(\varepsilon_{\Omega_1 + 1})$.*

*Proof.* Property (2) is Lemma 4.6. We prove (1) and (3) simultaneously by transfinite induction on $\alpha \in [3, \mathrm{BHO})$:
- **Base $\alpha = 3$ ($W_4$, $|W_4| = \omega^4 = \omega^{1+3}$):** Lemma 4.3(3) and $2^{F_3(3)} \ggg 120 = 8 L(W_4)$.
- **Successor $\alpha \mapsto \alpha + 1$:** Any canonical sorted-`OT` tree with $|T| = \omega^{1 + \alpha + 1}$ is obtained by appending a depth-1 `()` child to $T_\alpha$ ($|T_\alpha| = \omega^{1 + \alpha}$). Lemma 4.4 propagates (1), (2), and (3) with constant $C = 8$.
- **Limit $\alpha = \omega$ ($T_\omega = \texttt{(((}$, $|T_\omega| = \omega^\omega$):** Lemma 4.5(2).
- **General Limit $\lambda \in (\omega, \mathrm{BHO})$:** Let $T = T_\lambda$ have $|T| = \omega^\lambda$ ($\lambda > \omega$, so $1 + \lambda[x] = \lambda[x]$ for all $x \ge 1$) and last node $(a_r, b_r)$ ($a_r \ge 1$, not $(1, 0)$). Fix $x \ge 4$ and **any** $k \ge 8 L(T) x$ (no upper bound on $k$). Write $r := L(T) / M \ge 1$, where $M := |P|$ is the Turn-1 pattern length. Turn 1 produces $w_1 = w_{\text{core}}[:v] \cdot P^\infty[0..s^* + M - 1]$ at $n' = 1$ with $q := \lfloor s^*/M \rfloor + 1 \ge 8 r x + 1$ full copies of $P$. For each $1 \le j \le q$, let $U_j := (w_{\text{core}}[:v] \cdot P^j).\mathrm{rstrip}(\texttt{C})$ denote the exact tree with $j$ copies of the expansion block. By Universal Left-Prefix Preservation (Lemma 4.1(4)), execution deterministically unwinds step-by-step through the exact sequence of configurations $(U_q, k_q) \to (U_{q-1}, k_{q-1}) \to \cdots \to (U_{j^*}, k_{j^*})$ without ever modifying $U_{j^*}$ prior to arrival. We split on the four exhaustive structural cases:

  1. **Case 2A ($b_r = 1$, nearest `0`-ancestor $v = \texttt{(} C(\texttt{[]}) \texttt{)} \neq \texttt{([}$):** Because children are sorted and $v \neq \texttt{([}$, $C(\emptyset)$ is a `0`-rooted sorted-`OT` tree with $|C(\emptyset)| \ge \varepsilon_0 > \omega^4$ and $|C(\emptyset)| < |T|$. Moreover $U_j = U_{j-1} \oplus_{d_j} C(\emptyset)$ with $d_{U_{j-1}} - d_j + 3 = d(C(\emptyset)) - \Delta_a + 3$ ($\Delta_a := a_r - a_v \ge 1$) and $L(C(\emptyset)) = M + \Delta_a$. Applying Lemma 4.6 to Copy $j$ of $C(\emptyset)$ gives exact cancellation of $d(C(\emptyset))$:
     $$k_{j - 1} \;=\; H_{U_{j-1}, d_j}\bigl(C(\emptyset), k_j\bigr) + d(C(\emptyset)) - \Delta_a + 3 \;\ge\; \frac{4}{3} k_j + \frac{4}{3}(M + \Delta_a) - \Delta_a \;>\; \frac{4}{3} k_j + \frac{4}{3} M.$$
     Set $j^* := x + 2$ if $v$ is the root and $a_r = 1$ (direct `[]` child of root, where $|U_{x+2}| = \omega^{\lambda[x]}$ since $U_{x+1} = \psi_0(\gamma_1 + C^x(\emptyset)) = \omega^{C^x(\emptyset)}$) and $j^* := x + 1$ otherwise (where $|U_{x+1}| = \omega^{\lambda[x]}$ directly). Iterating $k_{j-1} > \frac{4}{3} k_j + \frac{4}{3} M$ across all $q - j^* \ge (8 r - 1) x - 1 \ge 7 r x - 1$ outer copies yields $k_{j^*} > 4 M ((4/3)^{7 r x - 1} - 1)$. Since $L(U_{j^*}) \le L(T) + 2(x + 2) M = M(r + 2x + 4)$ and $4((4/3)^{7rx - 1} - 1) > 8(r + 2x + 4) x$ for all $r \ge 1, x \ge 4$ (at $r=1, x=4$: $9{,}453 > 416$), we enter $U_{j^*}$ with $k_{j^*} > 8 L(U_{j^*}) x$, whence IH(1) on $U_{j^*}$ gives $H_{U, d}(T, k) = H_{U, d}(U_{j^*}, k_{j^*}) > F_{\lambda[x]}(x) = F_\lambda(x)$.

  2. **Case 2B ($b_r = 1$, nearest `0`-ancestor $v = \texttt{([}$):** Here $P = \texttt{OC}$ ($M = 2$), $q \ge 4 L(T) x + 2$, and $U_j$ replaces $v$ by $\texttt{(}^j$. Set $j^* := x + 2$ if $v$ is the root ($|U_{x+2}| = \omega \uparrow\uparrow (x+1) = \omega^{\varepsilon_0[x]}$) and $j^* := x + 1$ if $a_v \ge 1$ ($|U_{x+1}| = \omega^{\lambda[x]}$). Grouping the $q - j^*$ excess layers into $s := \lfloor (q - j^*)/2 \rfloor \ge (2 L(T) - 1) x - 1$ nested depth-$\ge 1$ copies of $W_1 = \texttt{((}$ and unwinding via Lemma 4.2(2) ($y \mapsto \frac{4}{3} y + 6$) arrives at $U_{j^*}$ with fuel $k_{j^*} \ge 18((4/3)^s - 1)$. Since $L(T) \ge 7$ and $L(U_{j^*}) \le L(T) + 3(x + 2)$, we have $18((4/3)^{(2L(T)-1)x - 1} - 1) > 8(L(T) + 3x + 6) x$ for all $L(T) \ge 7, x \ge 4$, so IH(1) on $U_{j^*}$ yields $H_{U, d}(T, k) > F_{\lambda[x]}(x) = F_\lambda(x)$.

  3. **Case 1 with `0`-parent ($b_r = 0$, immediate parent $p$ at depth $a_r - 1 \ge 1$ has label `0`):**
     - *If $p^- \neq \texttt{()}$:* Then $p^-$ is a `0`-rooted sorted-`OT` tree with $|p^-| \ge \omega$ and $L(p^-) = M$. Unwinding each sibling Copy $j$ of $p^-$ at depth $a_r - 1 \ge 1$ transforms fuel via $k_{j-1} = H_{U_{j-1}, a_r-1}(p^-, k_j) + d(p^-) + 3 \ge \frac{4}{3} k_j + \frac{4}{3} M$ (by Lemma 4.2(2) if $p^- = W_1$, Lemma 4.2(3)/4.3(1) if $p^- \in \{W_2, W_3\}$, and Lemma 4.6 if $|p^-| \ge \omega^4$). Iterating across $q - x \ge 7 r x$ copies yields $k_x > 4 M ((4/3)^{7rx} - 1) > 8 M (r + 2x + 2) x \ge 8 L(U_x) x$.
     - *If $p^- = \texttt{()}$ ($p = \texttt{((}$, $M = 3$, $q \ge \frac{8}{3} L(T) x + 1$):* Copy $j$ of `()` ($j = q, \dots, x+1$, entering fuel $y_t$ with $y_0 = 3$) has parent $p_{\text{par}}$ at depth $d_{\text{par}} = a_r - 2 \ge 0$. If $p_{\text{par}}$ has label `0`: at $t = 0$, spawning $\rho_0$ of length $s^*(3) \ge 3$ starting with `OCO` gives $y_1 \ge 10$; for $t \ge 1$ ($y_t \ge 10$), either $s^*(y_t) < L(p_{\text{par}}^-)$ (where $\rho_t$ has $|\rho_t| \ge \omega^4$, or $\rho_t = W_3$ at $y_t \in \{10, 11\}$ giving $y_{t+1} \ge 31 > \frac{4}{3} y_t$) or $s^*(y_t) \ge L(p_{\text{par}}^-)$ ($c \ge 1$ copies of $p_{\text{par}}^-$ with $|p_{\text{par}}^-| \ge \omega^4$ since $j - 1 \ge x \ge 4$), so Lemma 4.6 yields $y_{t+1} > \frac{4}{3} y_t$ in every subcase (exact $e_\rho$-cancellation!). If $p_{\text{par}}$ has label `1`: popping Copy $j$ spawns a `[`-rooted prefix $\rho_t$ of length $s^*_1 \ge y_t$ at depth $d_{\text{par}} \ge 1$; by Span Monotonicity, when $\rho_t$ reduces to its leftmost `[]` leaf, entering fuel is $k' \ge s^*_1 - 1 \ge y_t - 1$, triggering Case 2 on that `[]` leaf with $s^*_2 \ge k' + 2 \ge y_t + 1$, which spawns a `0`-rooted sorted-`OT` prefix (or $c \ge 1$ nested copies) starting with `([` ($\ge \varepsilon_0$), so Lemma 4.6 gives $y_1 > 10$ and $y_{t+1} \ge \frac{4}{3} s^*_2 + 3 > \frac{4}{3} y_t$ for all $t \ge 1$. Hence after $q - x \ge (\frac{8}{3} L(T) - 1) x$ peels, $y_{q-x} \ge 10 (4/3)^{(\frac{8}{3} L(T) - 1) x - 1} > 8(L(T) + 3x) x \ge 8 L(U_x) x$.
     In both subcases, $U_x$ satisfies $\log_\omega |U_x| = \lambda[x]$ directly, except when root left-absorption occurs ($|T| = \psi_0(\gamma_1 + \varepsilon_\xi \cdot \omega) = \omega^{\varepsilon_\xi \cdot \omega}$ with $\varepsilon_\xi = \psi_0(\gamma_1)$), in which case $\log_\omega |U_x| = \varepsilon_\xi \cdot (x + 1) \succ_1 \varepsilon_\xi \cdot x = \lambda[x]$; in either case IH(1) on $U_x$ plus Definition 5.0(1) yields $H_{U, d}(T, k) > F_{\log_\omega |U_x|}(x) \ge F_{\lambda[x]}(x) = F_\lambda(x)$.

  4. **Case 1 with `1`-parent ($b_r = 0$, immediate parent $p$ at depth $a_r - 1 \ge 1$ has label `1`):** Each sibling Copy $j$ of the `[`-tree $p^-$ ($M = |\mathrm{enc}(p^-)| + u + 1$) sits after $U_{j-1} \cdot \texttt{C}^{u+1}$ at depth $d' = a_r - 1 \ge 1$. When Copy $j$ reduces to its leftmost `[]` leaf, Span Monotonicity gives entering fuel $k' \ge k_j + |\mathrm{enc}(p^-)| - 2$. Case 2 fires on that `[]` leaf (nearest `0`-ancestor $v_0$ inside $U_{j-1}$, pattern $P_0 = V_0 \cdot \texttt{C}^{u+1}$ of length $M_0 = L(V_0) - \Delta_0$ starting with `([` by sortedness, $|V_0| \ge \varepsilon_0$ and $|V_0| < |T|$), emitting $P_0^\infty[0..s^*-1]$ with $s^* \ge k' + 2 \ge k_j + |\mathrm{enc}(p^-)|$. If $s^* = 3$ ($k_j = 1, p^- = \texttt{[]}$), Lemma 4.2(2) on $W_1$ at depth $d' \ge 1$ gives $k_{j-1} \ge u + 10 > \frac{4}{3} k_j + M$; if $s^* \ge 4$ (whether $s^* < M_0$ or $s^* = c M_0 + r_0$ with $c \ge 1$ nested copies of $V_0$), Lemma 4.6 gives $k_{j-1} \ge \frac{4}{3} s^* + u + 3 \ge \frac{4}{3} k_j + \frac{4}{3}|\mathrm{enc}(p^-)| + u + 3 > \frac{4}{3} k_j + M$. Iterating across $q - x \ge 7 r x$ copies yields $k_x > 3 M ((4/3)^{7rx} - 1) > 8 M (r + 2x + 2) x \ge 8 L(U_x) x$, and $|U_x| = \omega^{\lambda[x]}$, so IH(1) on $U_x$ gives $H_{U, d}(T, k) > F_{\lambda[x]}(x) = F_\lambda(x)$.

- **Verification of (3) at General Limit $\lambda > \omega$:** Let $T_{\lambda[3]}$ be the canonical tree for $\lambda[3]$ ($U_3$ in Case 1, or $U_2$ under root left-absorption where $M \ge 7$; $U_4$ or $U_5$ in Case 2). By the exact length formulas $L(U_1) = L(T) - 3$ (Case 1, $M \ge 3$) and $L(U_1) = L(T) - 4$ (Case 2, $M \ge 2$), in every case $L(T_{\lambda[3]}) \ge L(T) + 1 > L(T)$. By IH(3) on $T_{\lambda[3]}$:
  $$2^{F_\lambda(3)} \;=\; 2^{F_{\lambda[3]}(3)} \;>\; 8\, L\bigl(T_{\lambda[3]}\bigr) \;>\; 8\, L(T). \qquad\blacksquare$$

---

## 6. Theorem 5: Exact Two-Sided Bounds for `BB(42)` (`BB42_BHO_TNF`)

**Theorem 5 (Provable Halting and Exact Two-Sided FGH Bounds for `BB42_BHO_TNF`).**
1. **Unconditional Provable Halting:** Starting from blank tape `0^∞` at `A@0`, `BB42_BHO_TNF` **provably halts** (in $\mathrm{ID}_1$), leaving exact final binary ones count $\Sigma(\mathtt{BB42}) = 2 H(w_0, 1) + 2 = 2 \cdot \mathrm{final\_\#}$.
2. **True-Buchholz Lower Bound (from Turn 300):** At step `698,706` (Turn 300), `BB42_BHO_TNF` deterministically reaches the 24-tree sorted-`OT` closed forest $w_{300} = T_0 \frown T_1 \frown \cdots \frown T_{23}$ at $n_{300} = 10, e_{300} = 2$ ($k_{300} = 12$):
   - **Exact Elementary Ignition ($T_{23} \dots T_{14}$):** Applying Lemma 4.1(3) and Lemma 4.2 sequentially across $T_{23}, T_{22}, T_{21}$ (`1`), $T_{20}\dots T_{17}$ ($\omega$), and $T_{16}, T_{15}$ ($\omega^2$) yields **exact fuel $k_{14} = 166$** entering $T_{14} = \texttt{((())(}$ ($\omega^{\omega+1}$):
     $$12 \xrightarrow{T_{23}} 15 \xrightarrow{T_{22}} 18 \xrightarrow{T_{21}} 22 \xrightarrow{T_{20}} 31 \xrightarrow{T_{19}} 40 \xrightarrow{T_{18}} 49 \xrightarrow{T_{17}} 58 \xrightarrow{T_{16}} 103 \xrightarrow{T_{15}} \mathbf{166}.$$
     On Turn 1 at $k_{14} = 166$, $T_{14}$ spawns **19 complete copies of `(((` ($\omega^\omega$)** plus trailing `((` ($e = 1, k = 2$). The trailing `((` outputs $6 \implies k = 11$ into Copy 19; Copy 19 (`(((` at $k = 11$) outputs exact $H(W_5, 3) = 162 \implies k = 167$ into Copy 18; Copy 18 expands to $W_{57}$ at $y_0 = 3$, and by Lemma 4.5's exact peel bound $y_{35} \ge 31(4/3)^{33} > 412{,}500 > 8 \cdot 69 \cdot 500 = 8 L(W_{22}) \cdot 500$, so Copy 18 outputs $> F_{21}(500) \gg 72 \cdot 11 = 8 L(\texttt{(((}) \cdot 11$. For every $v \ge 10$, Definition 5.0(2) gives $F_\omega(v+1) \ge F_2(F_\omega(v)) > 72(F_\omega(v) + 1)$, so iterating Lemma 4.5 across the remaining **17 copies** of `(((` yields:
     $$k_{13} \;=\; H(T_{14}, 166) + 5 \;>\; F_\omega^{17}(10) \;=\; F_\omega^8\bigl(F_\omega^9(10)\bigr) \;>\; F_\omega\bigl(F_{\omega + 1}(8)\bigr) \;\gg\; 56 \cdot \bigl(F_{\omega + 1}(8) + 1\bigr).$$
   - **Exact Forest Composition Through $T_{10}, T_3, T_1, T_0$ (with Explicit $8 L$ Thresholds & Buchholz FS Descents):** Passing through intermediate trees only increases fuel (by Lemma 4.1(1, 3)). Set $x_1 := F_{\omega+1}(8)$, $x_2 := F_{\varepsilon_0}(x_1)$, $x_3 := F_{\zeta_0+1}(x_2)$, and $x_4 := F_{\varphi_{\omega^{\omega+2}}(0)+1}(x_3)$ (all $\ge 4$):
     - **$T_{10} = \texttt{([}$ ($|T_{10}| = \varepsilon_0 = \omega^{\varepsilon_0}$, $L = 7$):** Entering at $k_{10} > k_{13} > 56 (x_1 + 1) = 8 L(T_{10})(x_1 + 1)$, Theorem 4 and Definition 5.0(2) give $H(T_{10}, k_{10}) > F_{\varepsilon_0}(x_1 + 1) \ge F_2(x_2) \gg 160(x_2 + 1) = 8 L(T_3)(x_2 + 1)$.
     - **$T_3 = \texttt{([[))(())(}$ ($|T_3| = \zeta_0 \cdot \omega^{\omega+1} = \omega^{\zeta_0 + \omega + 1}$, $L = 20$):** For every $z \ge 2$, $\zeta_0 + \omega + 1 \succ_z \zeta_0 + \omega \succ_z \zeta_0 + z \succeq_z \zeta_0 + 1$. Entering at $k_3 > 8 L(T_3)(x_2 + 1)$, Theorem 4 and Definition 5.0(1, 2) give $H(T_3, k_3) > F_{\zeta_0 + \omega + 1}(x_2 + 1) > F_{\zeta_0 + 1}(x_2 + 1) \ge F_2(x_3) \gg 352(x_3 + 1) = 8 L(T_1)(x_3 + 1)$.
     - **$T_1 = \texttt{([[(())()())(())()())(())(}$ ($|T_1| = \omega^{\gamma_1 + \omega + 1}$ where $\gamma_1 = \psi_0(\psi_1(\psi_1(\omega + 2) + \omega + 2))$, $L = 44$):** Stripping $+\omega+2$ inside $\psi_1$ via Buchholz's FS (Definition 5.0) yields $\varphi_{\omega^{\omega+2}}(0) = \psi_0(\psi_1(\psi_1(\omega + 2))) \prec_1 \gamma_1$ (4 exact $\prec_1$ steps, hence $\prec_z$ for all $z \ge 1$) and $\gamma_1 + 1 \prec_z \gamma_1 + \omega + 1$ ($z \ge 2$). Entering at $k_1 > 8 L(T_1)(x_3 + 1)$, Theorem 4 and Definition 5.0(1, 2) give $H(T_1, k_1) > F_{\gamma_1 + \omega + 1}(x_3 + 1) > F_{\varphi_{\omega^{\omega+2}}(0) + 1}(x_3 + 1) \ge F_2(x_4) \gg 664(x_4 + 1) = 8 L(T_0)(x_4 + 1)$.
     - **$T_0 = \texttt{([[[[[())(())()())^4(())(}$ ($|T_0| = \omega^{\psi_0(\beta_1) + \omega + 1}$, $L = 83$):** Stripping the four nested $+\omega+2$ tails inside $\beta_1$ and applying $\psi_1(1)[1] = \psi_1(0) = \Omega_1$ at the 5th `[` gives $\Omega_1 \uparrow\uparrow 4 = \psi_1^5(0) \prec_1 \beta_1$, whence $\psi_0(\Omega_1 \uparrow\uparrow 4) \prec_1 \psi_0(\beta_1)$ (17 exact $\prec_1$ steps, hence $\prec_z$ for all $z \ge 1$) and $\psi_0(\beta_1) + 1 \prec_z \psi_0(\beta_1) + \omega + 1$ ($z \ge 2$). Entering at $k_0 > 8 L(T_0)(x_4 + 1)$, Theorem 4 gives:
       $$\Sigma(\mathtt{BB42}) \;=\; 2 H(w_0, 1) + 2 \;>\; H(T_0, k_0) \;>\; F_{\psi_0(\Omega_1 \uparrow\uparrow 4) + 1}\!\Bigl(F_{\varphi_{\omega^{\omega+2}}(0) + 1}\!\bigl(F_{\zeta_0 + 1}(F_{\varepsilon_0}(F_{\omega+1}(8)))\bigr)\Bigr) \;>\; F_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10) \;\ge\; f_{\psi_0(\Omega_1 \uparrow\uparrow 4)}(10).$$
3. **Upper Bound (from Turn 1):** On every turn of $\Phi$ from span $S \ge 3$ ($n \ge 1$), Theorem 1 gives $s^* \le m_{\text{copy}} + M \le S - 1$ (since $S = |A_0| + M + m_{\text{copy}} + 1$), so:
   - $S' = S + 1 + (s^* - (m_{\text{copy}} + 1)) \le S + M \le 2S - 1 < 2S$, and
   - total copies of $P$ (including any partial prefix): $\lceil (s^* + M)/M \rceil \le \lceil (S - 1)/2 \rceil + 1 \le S$ (since $M \ge 2, S \ge 3$).
   Defining the doubled-step Hardy hierarchy $G_0(S) = S$, $G_{\alpha+1}(S) = G_\alpha(2S)$, $G_\lambda(S) = G_{\lambda[S]}(2S)$ (using Definition 5.0's Buchholz fundamental sequences), we have $G_{\alpha+\beta}(S) = G_\alpha(G_\beta(S))$, and transfinite induction on $|w|$ gives $H(w, n) < G_{|w|}(S)$ for all $S \ge 3$. Since $G_1(S) = 2S < F_1(S)$, $G_\omega(S) = 2^{S+1} S < F_2(S)$, and inductively $G_{\omega^\gamma}(S) < F_{\gamma + 1}(S)$ for all $\gamma \ge 1, S \ge 2$ (at limit $\gamma = \lambda$: $G_{\omega^\lambda}(S) = G_{\omega^{\lambda[S]}}(2S) < F_{\lambda[S]+1}(2S) \le F_{\lambda[2S+1]}(2S+1) = F_\lambda(2S+1) \le F_\lambda^2(S) \le F_{\lambda+1}(S)$ via Definition 5.0), evaluating at **Turn 1** ($w_1 = \texttt{([[[[[((}$, $\alpha_1 = \psi_0(\Omega_1^{\Omega_1^{\Omega_1^{\Omega_1^{\omega^\omega}}}})$, $S_1 = 21$, an epsilon number so $\omega^{\alpha_1} = \alpha_1$) gives $G_{\alpha_1}(21) < F_{\alpha_1 + 1}(21)$, and since $\alpha_1 \prec_1 \psi_0(\Omega_1 \uparrow\uparrow 5)[1]$ (61 exact $\prec_1$ steps) and $\psi_0(\Omega_1 \uparrow\uparrow 5)[n] + 1 \preceq_2 \psi_0(\Omega_1 \uparrow\uparrow 5)[n+1]$ implies $\alpha_1 + 2 \prec_{21} \psi_0(\Omega_1 \uparrow\uparrow 5)[21]$, we obtain:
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
