# Proof of the `BB(25, 26, 28, 29, 31, 32)` (and `34, 35`) LPrSS Self-Reflection Lower Bounds

**maxilism**

This document presents the complete mathematical proof of halting and Veblen fast-growing lower bounds for six canonical `1RB`-TNF blank-tape binary Turing machines:

- **Family 1 (`19 + 3d`, 2-pass direct):**
  - `LPRSS25_F2` ($25$ states, $d = 2$): $\mathrm{BB}(25) \ge \Sigma(25) > F_{\zeta_0}\!\bigl(G_2(4)\bigr)$ ($\Sigma = h_2 + 1$),
  - `LPRSS28_F2` ($28$ states, $d = 3$): $\mathrm{BB}(28) \ge \Sigma(28) > F_{\varphi_3(0)}\!\bigl(G_3(4)\bigr)$ ($\Sigma = h_2 + 1$),
  - `LPRSS31_F2` ($31$ states, $d = 4$): $\mathrm{BB}(31) \ge \Sigma(31) > F_{\varphi_4(0)}\!\bigl(G_4(4)\bigr)$ ($\Sigma = h_2 + 1$).
- **Family 2 (`20 + 3d`, 4-pass mirrored):**
  - `LPRSS26_F4` ($26$ states, $d = 2$): $\mathrm{BB}(26) \ge \Sigma(26) > F_{\zeta_0}\!\bigl(G_2(G_2(17))\bigr)$ ($\Sigma = h_4 + 1$),
  - `LPRSS29_F4` ($29$ states, $d = 3$): $\mathrm{BB}(29) \ge \Sigma(29) > F_{\varphi_3(0)}\!\bigl(G_3(G_3(61))\bigr)$ ($\Sigma = h_4 + 1$),
  - `LPRSS32_F4` ($32$ states, $d = 4$): $\mathrm{BB}(32) \ge \Sigma(32) > F_{\varphi_4(0)}\!\bigl(G_4(G_4(79))\bigr)$ ($\Sigma = h_4 + 1$).
- **Companion $d = 5$ extension (`34` and `35` states, Section 6):** With adapted constants $c_5 = 13/12$, $h \ge 11{,}304$, $K \ge 2400$, and $G_5^{(36)}(n) := \lfloor F_{\varphi_5(0)}(n)/36 \rfloor$, the same constructions yield $\mathrm{BB}(34) > F_{\varphi_5(0)}(G_5^{(36)}(4))$ and $\mathrm{BB}(35) > F_{\varphi_5(0)}(G_5^{(36)}(G_5^{(36)}(151)))$.

Every table parsing, well-formedness check, $23 + 4d$ core pair-action bisimulation, global `min_pos >= -2` left-wall invariance theorem, spotless blank-tape boot, all-$K \ge 2$ `J = 9` self-reflection return law, all-$K \ge 0$ framed halt with exact $\Sigma = K = h_{\text{final}} + 1$, and concrete end-to-end Pass 1 + Visit 1 execution of `LPRSS26_F4` (`1,629` exact binary steps) is kernel-certified in Lean 4.36.0 (`124` theorems total, `87` explicitly `#print axioms`-audited, zero `sorry`, zero `native_decide`, standard axioms only). Section 7 gives the complete theorem-by-theorem map and formalization scope boundary.

---

## 1. Conventions, Veblen Hierarchy, and Pointwise Monotonicity

### 1.1 Binary Turing Machines and 2-Bit LPrSS Encoding

A $Q$-state binary Turing machine starts in state `A` (`0`) at cell `0` on an all-zero two-way infinite tape. Each transition reads a bit $s \in \{0,1\}$, writes $w \in \{0,1\}$, moves left (`L`, $-1$) or right (`R`, $+1$), and enters a working state or the explicit halting state `Z` (counting the final write and shift into `Z` as one step). In canonical `1RB`-TNF strings, `A..Y` denote states `0..24`, `Z` denotes halt, and `a..z` denote states `25..50`.

The LPrSS macro-machine acts on aligned 2-bit blocks over the 4-symbol alphabet:
$$\Sigma_4 \;=\; \{\,Z = 00,\quad G = 01,\quad O = 10,\quad C = 11\,\}.$$
For $d \ge 2$, a finite integer sequence $v = (a_0, a_1, \dots, a_n)$ with $a_0 = 0$ and $0 \le a_{i+1} \le a_i + d$ is encoded as the block word
$$\mathrm{word}(v, d) \;=\; \prod_{i=0}^{n-1} O\, C^{\,d + a_i - a_{i+1}},$$
where the final vertex $a_n$ has an implicit trailing marker. Vertex $i$ sits at block coordinate $s_i = (d+1)i - a_i$, which strictly increases by at least $1$ per vertex. In particular, when $d \in \{2, 3, 4\}$ ($d + 1 \le 5$), the condition $5m \le h$ guarantees $s_{m-1} \le 5(m - 1) < 5m \le h$, so the first $m$ vertices fit inside width $h$.

A valid pass configuration for $(v, h)$ places sentinel block `0` (`Z = 00`) at logical cells `(-2, -1)`, followed at logical cells $\ge 0$ by $\mathrm{word}(v, d)$ (with any `O` optionally represented by `G = 01`, since `S` and `T` treat `O` and `G` identically), a separator `Z`, and $h - |\mathrm{word}(v, d)| \ge 1$ trailing `O` blocks, with the head at logical cell $2|\mathrm{word}(v, d)| - 1$ in macro-state `S`.

In one bounded-width $\mathrm{LPrSS}_d$ round on $(v, h)$:
- If $a_n = 0$, the final zero is deleted: $(v, h) \mapsto (v[:-1], h)$.
- If $a_n > 0$, let $p < n$ be the largest index with $a_p < a_n$, set $\Delta = a_n - a_p - 1 \in \{0, \dots, d-1\}$, and write $v = U B a_n$ where $B = v[p:n]$. The machine forms the prefix of $U B (B + \Delta) (B + 2\Delta) \cdots$ stopping at the first vertex whose block coordinate $s_j = (d+1)j - a'_j$ exceeds $h$; that coordinate becomes the new width $h' > h$.

### 1.2 Veblen Fast-Growing Hierarchy and Pointwise Monotonicity on $\mathbb{N}_{\ge 1}$

Let $\varphi_0(\alpha) = \omega^\alpha$ and let $\varphi_i$ ($i \ge 1$) be the standard Veblen function enumerating the common fixed points of $\{\varphi_j : j < i\}$ (so $\varphi_1(0) = \varepsilon_0$ and $\varphi_2(0) = \zeta_0$). For Veblen normal form ordinal expressions $< \Gamma_0$ (written as finite non-increasing sums of additive principal terms $\varphi_i(\beta)$ with $\beta < \varphi_i(\beta)$) and $n \ge 1$, the fundamental sequences are:
$$\begin{aligned}
(U + L)[n] &= U + L[n] && (U \neq 0,\; L \text{ a limit principal term}), \\
(\omega^{\beta+1})[n] &= \omega^\beta \cdot (n + 1), \\
\varphi_i(\mu)[n] &= \varphi_i(\mu[n]) && (\mu \text{ a nonzero limit},\; i \ge 0), \\
\varphi_1(0)[n] &= \varphi_0^{\,n}(1), \\
\varphi_i(0)[n] &= \varphi_{i-1}^{\,n}(0) && (i \ge 2), \\
\varphi_i(\beta+1)[n] &= \varphi_{i-1}^{\,n}\!\bigl(\varphi_i(\beta) + 1\bigr) && (i \ge 1).
\end{aligned}$$
The fast-growing hierarchy $(F_\alpha)_{\alpha < \Gamma_0}$ on $\mathbb{N}_{\ge 1}$ is defined by:
$$F_0(x) = x + 1, \qquad F_{\alpha+1}(x) = F_\alpha^{\,x+1}(x), \qquad F_\lambda(x) = F_{\lambda[x]}(x) \qquad (x \ge 1).$$
Note that hzyhhzy's `bb24-27-30` Sections 5.1–5.2 bound single-step stack descents using a growing budget $m = b^2$ rather than proving pointwise monotonicity of $x \mapsto F_{\varphi_d(0)}(x)$. Because our reflection bounds compose $F_{\varphi_d(0)}$ across passes, we prove pointwise strict monotonicity on $\mathbb{N}_{\ge 1}$ directly from the fundamental sequences above.

**Lemma 1.1 (Veblen Step-Down Property).** *For $y \ge 1$, define the one-step descent relation $\to_y$ on Veblen normal form ordinals $< \Gamma_0$ by $\alpha + 1 \to_y \alpha$ and $\lambda \to_y \lambda[y]$ (for limit $\lambda$), and let $\to_y^*$ denote its reflexive-transitive closure. Then for every $y \ge 1$ and $x \ge 1$:*
1. *For every $j \ge 0$ and every fixed point $\xi = \varphi_j(\xi)$, we have $\varphi_j(\xi + 1) \to_y^* \xi + 1 \to_y \xi$.*
2. *For every Veblen normal form limit $\lambda < \Gamma_0$, we have $\lambda[x + 1] \to_{x+1}^* \lambda[x]$.*

*Proof.* Note first that by transfinite induction on $\gamma < \Gamma_0$, every ordinal satisfies $\gamma \to_y^* 0$ and every $\gamma > 0$ satisfies $\gamma \to_y^* 1$; moreover, $\alpha \to_y^* \beta$ implies $\delta + \alpha \to_y^* \delta + \beta$ whenever $\delta$ absorbs no term of the chain, and if $\gamma \to_y^* \delta$ contains no fixed point of $\varphi_k$ in $(\delta, \gamma]$, then applying $\varphi_k$ termwise preserves $\to_y^*$ (since $\varphi_k(\mu)[y] = \varphi_k(\mu[y])$ at limits, while at successors $\varphi_k(\eta+1) \to_y \varphi_{k-1}^y(\varphi_k(\eta)+1)$ reduces to $\varphi_k(\eta)$ once part (1) holds for $k-1$).

**Part (1)** proceeds by induction on $j \ge 0$:
- *$j = 0$:* Since $\omega^\xi = \xi \ge 1$ and $y \ge 1$,
  $$\varphi_0(\xi + 1) = \omega^{\xi+1} \;\to_y\; \omega^\xi(y + 1) = \xi + \xi y \;\to_y^*\; \xi + 1 \;\to_y\; \xi.$$
- *$j \ge 1$:* We have $\varphi_j(\xi + 1) \to_y \varphi_{j-1}^y(\xi + 1)$ because $\varphi_j(\xi) = \xi$. The smallest fixed point of $\varphi_{j-1}$ strictly above $\xi$ is $\varphi_j(\xi + 1)$ itself, so no fixed point of $\varphi_{j-1}$ lies in $(\xi, \varphi_j(\xi+1))$. By the induction hypothesis at $j - 1$, $\varphi_{j-1}(\xi + 1) \to_y^* \xi + 1$; applying $\varphi_{j-1}$ repeatedly $y - 1$ times preserves $\to_y^*$ (every intermediate ordinal lies strictly below $\varphi_j(\xi+1)$ and above $\xi$), giving $\varphi_{j-1}^y(\xi + 1) \to_y^* \dots \to_y^* \xi + 1 \to_y \xi$.

**Part (2)** proceeds by structural induction on Veblen normal form limits $\lambda < \Gamma_0$:
- *$\lambda = U + L$ ($U \neq 0$):* Immediate from $L[x+1] \to_{x+1}^* L[x]$.
- *$\lambda = \omega^{\beta+1}$:* $\omega^\beta(x + 2) = \omega^\beta(x + 1) + \omega^\beta \to_{x+1}^* \omega^\beta(x + 1)$ since $\omega^\beta \to_{x+1}^* 0$.
- *$\lambda = \varphi_1(0)$:* $\varphi_0(1) = \omega = \omega^{0+1} \to_{x+1} x + 2 \to_{x+1}^* 1$, and no fixed point of $\varphi_0$ lies in $[1, \varphi_1(0))$, so applying $\varphi_0^x$ preserves $\to_{x+1}^*$ and yields $\varphi_0^{x+1}(1) \to_{x+1}^* \varphi_0^x(1)$.
- *$\lambda = \varphi_i(0)$ ($i \ge 2$):* $\varphi_{i-1}(0) \to_{x+1}^* 0$, and no fixed point of $\varphi_{i-1}$ lies in $[0, \varphi_i(0))$, so applying $\varphi_{i-1}^x$ preserves $\to_{x+1}^*$ and yields $\varphi_{i-1}^{x+1}(0) \to_{x+1}^* \varphi_{i-1}^x(0)$.
- *$\lambda = \varphi_i(\beta+1)$ ($i \ge 1$):* Set $\xi = \varphi_i(\beta)$ (a fixed point of $\varphi_{i-1}$). Part (1) gives $\varphi_{i-1}(\xi + 1) \to_{x+1}^* \xi + 1$, and no fixed point of $\varphi_{i-1}$ lies in $(\xi, \varphi_i(\beta+1))$, so applying $\varphi_{i-1}^x$ yields $\varphi_{i-1}^{x+1}(\xi+1) \to_{x+1}^* \varphi_{i-1}^x(\xi+1)$.
- *$\lambda = \varphi_i(\mu)$ ($\mu < \varphi_i(\mu)$ a Veblen NF limit):* By induction hypothesis, $\mu[x+1] \to_{x+1}^* \mu[x]$. Since $\mu < \varphi_i(\mu)$ is in Veblen normal form, no fixed point of $\varphi_i$ lies in $(\mu[x], \mu]$, so applying $\varphi_i$ along the chain preserves $\to_{x+1}^*$, giving $\varphi_i(\mu[x+1]) \to_{x+1}^* \varphi_i(\mu[x])$. $\blacksquare$

**Theorem 1.2 (Pointwise Strict Monotonicity of $F_\alpha$ on $\mathbb{N}_{\ge 1}$).** *For every $\alpha < \Gamma_0$:*
1. *$F_\alpha(x) > x$ and $F_\alpha(x + 1) > F_\alpha(x)$ for all $x \ge 1$.*
2. *Whenever $\alpha \to_y^* \beta$ ($y \ge 1$), $F_\alpha(y) \ge F_\beta(y)$.*

*In particular, $x \mapsto F_{\varphi_d(0)}(x)$ is strictly increasing on $\mathbb{N}_{\ge 1}$ for every $d \ge 2$.*

*Proof.* By transfinite induction on $\alpha < \Gamma_0$:
- *$\alpha = 0$:* $F_0(x) = x + 1 > x$, $F_0(x+1) = x + 2 > x + 1 = F_0(x)$, and $\alpha \to_y^* \beta \implies \beta = 0$.
- *$\alpha = \gamma + 1$:* By IH on $\gamma$, $F_\gamma$ is strictly increasing and strictly inflationary ($F_\gamma(x) > x$). Hence $F_{\gamma+1}(x) = F_\gamma^{x+1}(x) \ge F_\gamma(x) > x$, and
  $$F_{\gamma+1}(x + 1) = F_\gamma^{x+2}(x + 1) > F_\gamma^{x+1}(x + 1) > F_\gamma^{x+1}(x) = F_{\gamma+1}(x).$$
  For (2), any nontrivial chain $\gamma + 1 \to_y \gamma \to_y^* \beta$ gives $F_{\gamma+1}(y) = F_\gamma^{y+1}(y) > F_\gamma(y) \ge F_\beta(y)$.
- *$\alpha = \lambda$ (limit):* By IH on $\lambda[x] < \lambda$, $F_\lambda(x) = F_{\lambda[x]}(x) > x$. For (2), any nontrivial chain $\lambda \to_y \lambda[y] \to_y^* \beta$ gives $F_\lambda(y) = F_{\lambda[y]}(y) \ge F_\beta(y)$ by IH on $\lambda[y] < \lambda$. Combining (2) at $y = x + 1$ with Lemma 1.1(2) ($\lambda[x+1] \to_{x+1}^* \lambda[x]$) and IH(1) on $\lambda[x]$ yields
  $$F_\lambda(x + 1) \;=\; F_{\lambda[x+1]}(x + 1) \;\ge\; F_{\lambda[x]}(x + 1) \;>\; F_{\lambda[x]}(x) \;=\; F_\lambda(x). \qquad \blacksquare$$

---

## 2. The Parametric `lprssMacro d` Core, Left-Wall Invariance, and `J = 9` Self-Reflection Portal

### 2.1 Core Bisimulation (`23 + 4d` Rules) and Global Left-Wall Invariance (`min_pos >= -2`)

For each $d \ge 1$, `lprssMacro d` (`lean/LPrSSMacro.lean`) has $7 + d$ macro-states — left-entry states `{S, B, R, T}` (entering 2-bit blocks at right bit offset `1`) and right-entry states `{K, A, F, P_1, ..., P_d}` (entering at left bit offset `0`) — with $22 + 4d$ internal block-to-block transitions plus the $(23 + 4d)$-th pass-exit rule `T(Z)` (`lprssMacro_rule_count`, yielding `31 / 35 / 39` core rules for $d = 2, 3, 4$).

| Macro State | Entry | `Z` (`00`) | `G` (`01`) | `O` (`10`) | `C` (`11`) |
|---|---|---|---|---|---|
| **`S`** | left (`@1`) | `Z R A` | `G R P_d` | `G R P_d` | `O L S` |
| **`B`** | left (`@1`) | `C R K` | `C L S` | `C L B` | `G L B` |
| **`R`** | left (`@1`) | *(unused)* | `G R K` | `C L R` | `G L R` |
| **`K`** | right (`@0`) | *(unused)* | `Z R P_1` | *(unused)* | `G R A` |
| **`A`** | right (`@0`) | `O L T` | `C R A` | `C L R` | `O R A` |
| **`F`** | right (`@0`) | `Z L B` | *(unused)* | `C L R` | *(unused)* |
| **`T`** | left (`@1`) | *exit `qExit` at `-2`* | `Z L S` | `Z L S` | `O L T` |
| **`P_1`** | right (`@0`) | `C R F` | `C R P_1` | `G L B` | `O R P_1` |
| **`P_j`** ($2 \le j \le d$) | right (`@0`) | `C R F` | `C R P_j` | `C R P_{j-1}` | `O R P_j` |

**Theorem 2.1 (Core Bisimulation & Global Left-Wall Invariance — Lean 4 Kernel-Certified).** *For each $d \in \{2, 3, 4\}$:*
1. *In `lprssMacro d`, every internal transition preserves entry-side polarity (`lprssMacro_dir_polarity`), no left-entry state ever moves left off sentinel block `0 = Z` (`lprssMacro_left_wall_at_Z`), and `ValidHeadPos` is preserved inductively (`lprssMacro_step_preserves_validHeadPos`).*
2. *Every Family 1 champion (`LPRSS25_F2`, `LPRSS28_F2`, `LPRSS31_F2`) satisfies `SimulatesLPrSS d` (`lprss*_sim_core`), and every Family 2 champion (`LPRSS26_F4`, `LPRSS29_F4`, `LPRSS32_F4`) satisfies `SimulatesLPrSSMirrored d` (`lprss*_sim_core`), faithfully simulating all $23 + 4d$ core rules strictly inside each 2-bit block `[0, 1]`.*
3. *Consequently, by `lprss*_left_wall_invariant` and `lprss*_pass_exit_left_wall` (built on `MacroReturn.framed_runInBounds`), any sequence of `lprssMacro d` core steps (including the final `T(Z)` exit into the hook entry state `qExit` = `19` for `F2` / `22` for `F4` at logical cell `-2`) lifts to the binary `1RB`-TNF machine on any arbitrary left prefix `L` placed at logical positions $\le -3$, keeping EVERY intermediate binary tape access strictly at logical position $\ge -2$ and leaving every bit of `L` completely untouched.*

Combined with hzyhhzy's Section 3 well-founded natural-sum Veblen descent (valid for all $d \ge 2$), every $\mathrm{LPrSS}_d$ pass terminates in finitely many rounds without ever inspecting positions $\le -3$, arriving at `qExit` at logical position `-2` on the exact halting wall
$$L \; \underbrace{00}_{-2,-1} \; \underbrace{(10)^K}_{0\dots 2K-1} \; 0^\infty \qquad (K = h_{\text{out}} + 1 \ge 2).$$

### 2.2 The $d$-Independent `J = 9` Self-Reflection Portal (Left-to-Right, Exact `8K - 1` Steps)

In the base `18 + 3d` numbering (`0..17+3d`, where `phase(1) = 8` and `phase(j) = 21 + 3(j - 2)` for $j \ge 2$), transitions `(12, 0)` and `(17, 0)` are unused by every active rule of `lprssMacro d`, and the pass exits at `state 18` reading `0` at logical position `-2`.

When a reflection hook updates the counter bits at logical positions $\le -3$, restores `00` on `(-2, -1)`, and enters the base portal state `J = 9` (TNF state `2` in `F2`; TNF state `8` in mirrored `F4`) at logical position `0` (reading `1` of the first `O = 10` block), the machine executes a **left-to-right** sweep in logical coordinates across `(10)^K 00` for **every $K \ge 2$**:

1. **Preamble (`10` steps):** Starting from `(qJ, pos = 0)` on `1010`, the first step executes `(9, 1) -> 0R(phase(d) + 1)`, temporarily exiting the `0..20` core into state `phase(d) + 1` (`22, 25, 28, 31` for $d = 2, 3, 4, 5$; TNF state `20` in `F2`, `13` in `F4`). Because the transition `(phase(d) + 1, 0) = 1R6` (entering macro-state `F` = base state `6`) is **invariant across all $d \ge 2$**, the preamble completes identically for every $d \ge 2$, converting cells `0..3` from `1010` to `0101` and landing at `(qA, pos = 4)`.
2. **Inductive block loop (`8` steps per block, $K - 2$ iterations):** From `(qA, pos = 2j)` on cells `(2j - 2 .. 2j + 1) = 0110`, `8` steps rewrite `(2j - 2 .. 2j + 1)` to `0101` and advance to `(qA, pos = 2j + 2)`.
3. **Right-end turnaround (`5` steps at $j = K$):** From `(qA, pos = 2K)` on `(2K - 2 .. 2K + 1) = 0100`, `5` steps rewrite those four cells to `0010` (`Z O`) and land at `(qS, pos = 2K - 3)`.

The exact step count of the `J = 9` sweep is $10 + 8(K - 2) + 5 = 8K - 1$ for all $K \ge 2$, staying strictly on logical positions $\ge 0$ (`f2_j9_portal`, `f4_j9_portal`). The resulting tape is
$$L' \; \underbrace{00}_{-2,-1} \; \underbrace{(01)^{K-1}}_{G^{K-1}} \; \underbrace{00}_{Z} \; \underbrace{10}_{O} \; 0^\infty \qquad (\text{head at } 2K - 3 \text{ in } S).$$
Since `S` and `T` treat `G` (`01`) and `O` (`10`) identically, $G^{K-1} Z O$ is a valid $\mathrm{LPrSS}_d$ configuration for the maximal-slope chain
$$V_{\text{next}} = \bigl(0,\, d,\, 2d,\, \dots,\, (K - 1)d\bigr) \qquad \text{at width } h_{\text{next}} = K = h_{\text{prev}} + 1.$$

### 2.3 Counter Hooks, Exact Reflection Times, and Exact Halt Ones ($\Sigma = h_{\text{final}} + 1$)

Let $Q_b = 18 + 3d$ in base numbering (`Y = Q_b`, `a = Q_b + 1`):

| Family | States | Hook Transitions (Base Numbering) | Reflection Counter & Exact Step Counts ($\forall K \ge 2$) | Framed Halt ($\forall K \ge 0$) |
|---|---:|---|---|---|
| **Family 1 (`F2`)** | $19 + 3d$ | `12_0=1L19`, `17_0=0R9`, `18_0=0LY`; `Y=(1R14, 0RH)` | Visit 1 (`0 -> 1`): `4` + `(8K - 1)` = **`8K + 3`** | Visit 2 (`1 -> 0`, `0RZ`): **`2`** steps, **$\Sigma = K = h_2 + 1$** |
| **Family 2 (`F4`)** | $20 + 3d$ | `12_0=0R9`, `17_0=0R12`, `18_0=0La`; `Y=(1R14, 0RH)`, `a=(1R17, 0LY)` | Visit 1 (`00 -> 01`): **`8K + 3`**; Visit 2 (`01 -> 10`): `6` + `(8K - 1)` = **`8K + 5`**; Visit 3 (`10 -> 11`): **`8K + 3`** | Visit 4 (`11 -> 00`, `0LZ`): **`3`** steps, **$\Sigma = K = h_4 + 1$** |

In both families, the unique halt transition at `(Q - 1, 1)` writes `0` (`0RZ` in `F2`, `0LZ` in mirrored `F4`), clearing all left counter bits to `0` while leaving all $K = h_{\text{final}} + 1$ ones of `(10)^K` untouched (`countOnes_f2_halt`, `countOnes_f4_halt` in `lean/LPrSSMacro.lean`).

**Theorem 2.2 (Unconditional Halting of All Six Champions).** *Combining the spotless blank-tape boots (`lprss*_boot`), core bisimulation and `min_pos >= -2` left-wall invariance (Theorem 2.1), pass termination (`hzyhhzy` Section 3), all-$K \ge 2$ reflection laws (`lprss*_visit*_return`), and all-$K \ge 0$ framed halts (`lprss*_visit*_halt`), all six canonical `1RB`-TNF machines `LPRSS{25,28,31}_F2` and `LPRSS{26,29,32}_F4` halt unconditionally from the blank tape `0^\infty` with exact ones count $\Sigma = h_{\text{final}} + 1$.* $\blacksquare$

---

## 3. Upstream Simulation Interface for Arbitrary $x_0 \ge 3$ ($d \in \{2, 3, 4\}$)

We summarize the exact quantitative hypotheses of hzyhhzy's `bb24-27-30` Sections 3–6 for $d \in \{2, 3, 4\}$ (where $d + 1 \le 5$, so $5m \le h$ retains the first $m$ vertices; Section 6 below adapts every constant to $d = 5$):

1. **Exact Prefix Reachability (Section 3):** Because each round decreases sequence length by at most $1$ (only on root deletion) and $h$ is non-decreasing, any prefix of the current sequence is eventually reached exactly at some width $h' \ge h$.
2. **4-Vertex Lemma (Section 4, Eq. 3):** Let $c := 11/10$. If a prefix $Y$ of $p$ vertices is followed by a $4$-vertex root tree (or if $Y$'s last tree has $\ge 4$ vertices and is followed by $y > 0$ with $5(p + 4) \le h$, so lowering $y \to 1$ copies that tree horizontally and retains its first $4$ vertices), then with available width $z = h - 5p \ge 20$ and $k = \lfloor z / 15 \rfloor \ge 1$, upon returning to $Y$ the new available width satisfies
   $$z_{\text{new}} = h_{\text{new}} - 5p \;\ge\; 15 \sum_{i=1}^{k} c^i \;=\; 165(c^k - 1), \qquad\text{so } h_{\text{new}} > 165(c^k - 1).$$
   Moreover, whenever $h \ge 8192$ and $5p \le h/2$, we have $k \ge 273$, $h < 30(k + 1)$, $15 c^{273} > (30 \cdot 274)^3$, and $c > (275/274)^3$, whence $h_{\text{new}} > 15 c^k > h^3$ by induction on $k \ge 273$.
3. **Stack Budget and Simulation Invariant (Sections 5.1–6.3, Eqs. 4–6) for All $x_0 \ge 3$:**
   Although hzyhhzy evaluates only $x_0 \in \{4, 5\}$, every step of Sections 5.1–6.3 holds verbatim for **all $x_0 \ge 3$** and all $d \in \{2, 3, 4\}$:
   - Starting from $Z_{d, x_0} = \varphi_{d-1}^{x_0}(0)$ ($|Z_{d,x_0}| = x_0$), $B = \omega^{Z_{d,x_0}}$ ($|B| = x_0 + 1$), and $b = x_0 + |B| + 2 = 2x_0 + 3 \ge 9$, each stack update satisfies $|B'| \le (x + 1)|B| < b^2$ and $b' = x' + |B'| + 2 \le b^2$ (Eq. 5).
   - Setting $Q := (0, d, \dots, x_0 d)$ of length $s = x_0 + 1 \ge 4$ and $X := Q_0 Q_1$ (where $Q_j = Q + j$, length $M = |X| = 2s = 2x_0 + 2$), $Q_0$ is a root tree of size $s \ge 4$ (providing the $4$-vertex margin at the root precisely because $x_0 \ge 3$), and $Q_1$ attaches to $Q_0$'s root via weight $1$ with $x_0$ internal weight-$d$ edges, embedding $A = \omega^{Z_{d,x_0}}$.
   - With $m = b^2 \ge 16$ ($m + 2 \le \frac{9}{8} b^2$), the invariant
     $$h \;\ge\; \max\!\bigl\{8192,\; 32 b^2 (M + 4)\bigr\} \tag{Eq. 6}$$
     implies $5((m + 2)M + 4) \le \frac{45}{8} b^2 (M + 4) < 16 b^2 (M + 4) \le h / 2$, $M' + 4 \le \frac{9}{8} b^2 (M + 4) < h/16$, and $(b')^2 \le b^4 < h^2 / 32^2$, giving $32 (b')^2 (M' + 4) < h^3 / 512 < h^3 < h'$.
   - Just before the final stack pop (`0`), $x = F_{\varphi_d(0)}(x_0) - 1$ and $b = x + 1 + 2 = F_{\varphi_d(0)}(x_0) + 2$, so Eq. (6) yields the strong lower bound
     $$h_{\text{out}} \;\ge\; 128\!\left(F_{\varphi_d(0)}(x_0) + 2\right)^2 \;>\; F_{\varphi_d(0)}(x_0) + 30. \tag{Eq. 7}$$

---

## 4. Theorem 3: Reflected-Pass Amplification Lemma ($K \ge 1500$, $d \in \{2, 3, 4\}$)

**Theorem 3 (Reflected-Pass Amplification Lemma).** *Fix $d \in \{2, 3, 4\}$. Suppose an $\mathrm{LPrSS}_d$ pass starts in state `S` on $G^{K-1} Z O$, i.e., $V_0 = (0, d, 2d, \dots, (K - 1)d)$ at width $h_0 = K \ge 1500$. Then the pass terminates with final width*
$$h_{\text{out}} \;\ge\; 128\!\left(F_{\varphi_d(0)}\!\left(\left\lfloor \frac{K}{30} \right\rfloor\right) + 2\right)^2 \;>\; F_{\varphi_d(0)}\!\left(\left\lfloor \frac{K}{30} \right\rfloor\right) + 30.$$

*Proof.* Set $x_0 := \lfloor K / 30 \rfloor \ge 50$, $s := x_0 + 1 \ge 51$, $Q := (0, d, \dots, x_0 d)$, and $c := 11/10$. All finite rational inequalities below are checked in exact arithmetic by `verify.py`.

1. **Prefix reachability and initial expansion:** Since $x_0 \le K/30 < K - 1$ and $(x_0 + 1)d \ge 102 \ge 2$, exact prefix reachability arrives at $(Q, 2)$ with some width $h_1 \ge h_0 = K$. Because $Q[0] = 0 < 2 \le d = Q[1]$, the parent of `2` is index $0$ with $\Delta = 1$, producing $Q_0 Q_1 Q_2 Q_3, 4, \dots$. Both the prefix and a $4$-vertex horizontal copy fit inside $h_1$ since
   $$5(4s + 4) = 20x_0 + 40 \;\le\; \frac{2}{3} K + 40 \;\le\; K \;\le\; h_1 \qquad (\forall K \ge 120).$$

2. **4-Vertex Lemma, Step 1** at $Y_1 = Q_0 Q_1 Q_2 Q_3$ ($p_1 = 4s$, root tree of size $4s \ge 204 \ge 4$):
   $$z_1 = h_1 - 5p_1 \;\ge\; K - 20(x_0 + 1) \;\ge\; \frac{K}{3} - 20 \;\ge\; 480 \;\ge\; 20,$$
   so $k_1 = \lfloor z_1 / 15 \rfloor \ge 32$ and $k_1 > \frac{K}{45} - \frac{7}{3} > \frac{K}{45} - 3$, whence $K < 45(k_1 + 3)$. We claim $165(c^{k_1} - 1) > 90(k_1 + 3)$ for all $k_1 \ge 32$:
   - *Base $k_1 = 32$:* $165(c^{32} - 1) = 3318.773\dots > 3150 = 90 \cdot 35$.
   - *Step $k \to k + 1$:* the left side increases by $16.5\,c^k \ge 16.5\,c^{32} = 348.377\dots > 90$, while the right side increases by $90$.
   Hence upon returning to $Y_1$, $h_2 > 165(c^{k_1} - 1) > 90(k_1 + 3) > 2K$.

3. **4-Vertex Lemma, Step 2** at $Y_2 = Q_0 Q_1 Q_2$ ($p_2 = 3s$, followed by `3 > 0`, $5(3s + 4) \le \frac{K}{2} + 35 < 2K < h_2$):
   $$z_2 = h_2 - 5p_2 \;>\; 2K - \left(\frac{K}{2} + 15\right) \;=\; \frac{3}{2} K - 15 \;>\; K,$$
   so $k_2 = \lfloor z_2 / 15 \rfloor \ge \lfloor K / 15 \rfloor \ge 100$ and $K < 15(k_2 + 1)$. By induction on $k_2 \ge 100$, $165(c^{k_2} - 1) > 15{,}000(k_2 + 1)$:
   - *Base $k_2 = 100$:* $165(c^{100} - 1) = 2{,}273{,}636.036\dots > 1{,}515{,}000 = 15{,}000 \cdot 101$.
   - *Step $k \to k + 1$:* increases the left side by $16.5\,c^k \ge 16.5\,c^{100} = 227{,}380.10\dots > 15{,}000$.
   Hence upon returning to $Y_2$, $h_3 > 165(c^{k_2} - 1) > 15{,}000(k_2 + 1) > 1000 K$.

4. **4-Vertex Lemma, Step 3** at $X = Q_0 Q_1$ ($p_3 = M = 2s$, followed by `2 > 0`, $5(2s + 4) < K < h_3$):
   $$z_3 = h_3 - 5p_3 \;>\; 1000 K - \left(\frac{K}{3} + 10\right) \;>\; 999 K,$$
   so $k_3 = \lfloor z_3 / 15 \rfloor \ge \lfloor 66.6\,K \rfloor \ge 60 K \ge 90{,}000$. We prove $165(c^k - 1) > (k / 60)^3$ for all $k \ge 90{,}000$:
   - *Base $k = 90{,}000$:* since $k \mapsto 165(c^k - 1)$ is increasing, $165(c^{90000} - 1) > 165(c^{1000} - 1) \approx 4.075 \times 10^{43} > 1500^3 = (90{,}000 / 60)^3$.
   - *Step $k \to k + 1$:* the multiplicative ratio satisfies
     $$\frac{165(c^{k+1} - 1)}{165(c^k - 1)} \;=\; c + \frac{c - 1}{c^k - 1} \;>\; c \;=\; 1.1 \;>\; \left(\frac{1001}{1000}\right)^3 \;>\; \left(\frac{k + 1}{k}\right)^3.$$
   Hence upon returning to $X = Q_0 Q_1$, $h_4 > (k_3 / 60)^3 \ge K^3 \ge 1500^3 = 3.375 \times 10^9 > 8192$.

5. **Verification of Simulation Invariant Eq. (6) at $X = Q_0 Q_1$:** With $b = 2x_0 + 3$ and $M + 4 = 2x_0 + 6$,
   $$32 b^2 (M + 4) \;=\; 32(2x_0 + 3)^2 (2x_0 + 6) \;\le\; 32\!\left(\frac{1}{15} + \frac{6}{1500}\right)^3 K^3 \;\approx\; 0.01129\,K^3 \;<\; K^3 \;<\; h_4.$$
   Since $x_0 \ge 50 \ge 3$, Section 3 (Eq. 6 $\Rightarrow$ Eq. 7) applies directly at $X = Q_0 Q_1$ for $A = \omega^{\varphi_{d-1}^{x_0}(0)}$, proving the stated bound. $\blacksquare$

---

## 5. Proof of the Six Concrete Lower Bounds (`BB(25, 26, 28, 29, 31, 32)`)

Recall $G_d(n) := \lfloor F_{\varphi_d(0)}(n) / 30 \rfloor$ for $d \in \{2, 3, 4\}$. By Theorem 2.2, every machine halts from blank tape with exact ones count $\Sigma = h_{\text{final}} + 1$ and satisfies $\mathrm{BB}(s) \ge \Sigma(s)$.

### 5.1 Family 1: `LPRSS25_F2` ($25$), `LPRSS28_F2` ($28$), `LPRSS31_F2` ($31$)

1. **Blank-tape boot (`91` steps, `lprss{25,28,31}_f2_boot`):** Framed inside `20` blank cells, each machine boots cleanly with zero stray marks into $(0, d, 2d, 3d, 4d, 5d)$ at width $h = 8$.
2. **Literal 400-round binary checkpoint (`verify.py`):** Executing the canonical `1RB`-TNF table literally from `0^\infty` for 400 rounds reaches:
   - `LPRSS25_F2` ($d = 2$): `1,160,085` steps, `99` vertices, $h = 333$, with `v[:5] = [0, 2, 4, 6, 8]` and `v[5] = 9 >= 2`;
   - `LPRSS28_F2` ($d = 3$): `259,607` steps, `280` vertices, $h = 1109$, with `v[:5] = [0, 3, 6, 9, 12]` and `v[5] = 14 >= 2`;
   - `LPRSS31_F2` ($d = 4$): `297,465` steps, `283` vertices, $h = 1393$, with `v[:5] = [0, 4, 8, 12, 16]` and `v[5] = 19 >= 2`.
   In all three cases, $Q_4 = (0, d, 2d, 3d, 4d)$ ($x_0 = 4$, $s = 5$) is followed by $v[5] = 5d - 1 \ge 9 \ge 2$, and exact prefix reachability hits $(Q_4, 2)$ with $h \ge 333$.
3. **Pass 1 lower bound:** Three applications of the 4-Vertex Lemma from $h \ge 333$ at $Y_1 = Q_0 Q_1 Q_2 Q_3$ ($p = 20$), $Y_2 = Q_0 Q_1 Q_2$ ($p = 15$), and $X = Q_0 Q_1$ ($p = 10$) yield $k = (15, 29, 160)$ and $h \ge 6.923 \times 10^8 \gg \max\{8192,\; 32 \cdot 11^2 \cdot 14\} = 54{,}208$. Thus Eq. (6) holds at $X$ for $x_0 = 4$, and Eq. (7) yields
   $$h_1 \;\ge\; 128\!\left(F_{\varphi_d(0)}(4) + 2\right)^2 \;>\; F_{\varphi_d(0)}(4) + 30 \;\ggg\; 1500.$$
4. **Visit 1 reflection and Pass 2 (`lprss*_visit1_return`, Theorem 3, Theorem 1.2):** Visit 1 reflects $K_1 = h_1 + 1 > F_{\varphi_d(0)}(4)$ into $G^{K_1 - 1} Z O$. Since $\lfloor (h_1 + 1) / 30 \rfloor \ge G_d(4)$ (in fact strictly $>$ by Eq. 7), Theorem 3 and Theorem 1.2 give
   $$h_2 \;>\; F_{\varphi_d(0)}\!\left(\left\lfloor \frac{h_1 + 1}{30} \right\rfloor\right) \;\ge\; F_{\varphi_d(0)}\!\bigl(G_d(4)\bigr).$$
   Visit 2 halts in `2` steps (`lprss*_visit2_halt`) with $\Sigma = h_2 + 1 > F_{\varphi_d(0)}(G_d(4))$. $\blacksquare$

### 5.2 Family 2 (`d = 2`): `LPRSS26_F4` ($26$ States)

1. **Exact kernel-certified Pass 1 + Visit 1 (`1,629` binary steps, `lprss26_f4_blank_to_pass2_exact_1629` & `lprss26_f4_blank_to_pass2_lifted`):** Starting from blank tape `0^\infty`, `LPRSS26_F4` boots in `53` steps to `[0, 2]` at $h = 4$, completes all 14 rounds of Pass 1 in `1,421` steps (`1,474` cumulative) at exact width $h_1 = 18$ ($K_1 = 19$), and executes Visit 1 (`00 -> 01`) in `155 = 8 \cdot 19 + 3` steps (`1,629` cumulative), launching Pass 2 on `[0, 2, 4, ..., 36]` at $h = 19$ with counter `01` untouched at logical `-3`.
2. **Literal 400-round binary checkpoint of Pass 2 (`verify.py`):** Running 400 literal binary rounds of Pass 2 reaches `323` vertices, $h = 964$, with `v[:18] = [0, 2, 4, ..., 34]` ($Q_{17}$, $x_0 = 17$, $s = 18$) and `v[18] = 33 >= 2`. Direct verification confirms `lprss_advance(Q_17 + [2], 964, 2)` retains all `73` vertices $Q_0 Q_1 Q_2 Q_3, 4$ (`new_h = 965`).
3. **Pass 2 lower bound:** Applying the 4-Vertex Lemma twice from $h = 964$ at $Y_1 = Q_0 Q_1 Q_2 Q_3$ ($p = 72$, $5(72 + 4) = 380 \le 964$) and $Y_2 = Q_0 Q_1 Q_2$ ($p = 54$, $5(54 + 4) = 290 \le 7302$) yields $k_1 = 40 \implies h \ge 7302$ and $k_2 = 468 \implies h \ge 3.8838 \times 10^{21}$ upon returning to $Y_2$. By exact prefix reachability (Section 3), waiting until prefix $X = Q_0 Q_1$ ($M = 36$) preserves
   $$h \;\ge\; 3.8838 \times 10^{21} \;\gg\; \max\{8192,\; 32 \cdot 37^2 \cdot 40\} = 1{,}752{,}320$$
   (indeed Eq. (6) already holds at $Y_2$ itself since $32 \cdot 37^2 \cdot 58 = 2{,}540{,}864$). Hence Eq. (7) gives $h_2 > F_{\zeta_0}(17) + 30 \ggg 1500$.
4. **Passes 3 & 4 and Visit 4 Halt (`lprss26_f4_visit{2,3}_return`, `lprss26_f4_visit4_halt`):** Two applications of Theorem 3 and Theorem 1.2 yield $h_3 > F_{\zeta_0}(G_2(17)) + 30$ and $h_4 > F_{\zeta_0}(G_2(G_2(17)))$. Visit 4 halts in `3` steps with $\Sigma = h_4 + 1 > F_{\zeta_0}(G_2(G_2(17)))$. $\blacksquare$

### 5.3 Family 2 (`d = 3, 4`): `LPRSS29_F4` ($29$) and `LPRSS32_F4` ($32$)

1. **Blank-tape boot (`53` steps, `lprss{29,32}_f4_boot`) and 400 literal binary rounds (`verify.py`):** Each machine boots cleanly to `[0, d]` at $h = 4$; 400 literal binary rounds on the canonical TNF table reach:
   - `LPRSS29_F4` ($d = 3$): `1,152,429` steps, `75` vertices, $h = 312$;
   - `LPRSS32_F4` ($d = 4$): `1,641,261` steps, `71` vertices, $h = 445$.
2. **Exact 20,000-round arithmetic continuation (`verify.py`):** By Theorem 2.1, subsequent rounds of Pass 1 follow `lprss_advance(v, h, d)` verbatim. Replaying `lprss_advance` from round `400` to round `20,000` confirms the sequence remains nonempty throughout and reaches exact width $h^{(20000)} = 1848$ ($d = 3$) and $h^{(20000)} = 2370$ ($d = 4$). Since $h$ is non-decreasing and Pass 1 terminates,
   - `LPRSS29_F4` ($d = 3$): $h_1 \ge 1848 \implies K_1 = h_1 + 1 \ge 1849 \ge 1500 \implies \lfloor K_1 / 30 \rfloor \ge 61$;
   - `LPRSS32_F4` ($d = 4$): $h_1 \ge 2370 \implies K_1 = h_1 + 1 \ge 2371 \ge 1500 \implies \lfloor K_1 / 30 \rfloor \ge 79$.
3. **Three nested applications of Theorem 3 across Passes 2, 3, and 4:** Applying Theorem 3 and Theorem 1.2 across Visits 1–3 (`lprss{29,32}_f4_visit{1,2,3}_return`) yields $h_4 > F_{\varphi_3(0)}(G_3(G_3(61)))$ (`LPRSS29_F4`) and $h_4 > F_{\varphi_4(0)}(G_4(G_4(79)))$ (`LPRSS32_F4`), halting on Visit 4 in `3` steps (`lprss{29,32}_f4_visit4_halt`) with exact $\Sigma = h_4 + 1$. $\blacksquare$

---

## 6. Companion Extension to $d = 5$ (`BB(34)` and `BB(35)`)

The machine constructions `19 + 3d` (`F2`, $34$ states) and `20 + 3d` (`F4`, $35$ states), their $23 + 4d = 43$ local pair-actions, `min_pos >= -2` left-wall invariance, `91`-step / `53`-step boots, and all-$K \ge 2$ `J = 9` reflection laws extend identically to $d = 5$ (and all $d \ge 2$). However, because $d + 1 = 6 > 5$, the vertex-retention bound $5m \le h$ of Section 3 must be updated to $6m \le h$:

1. **Updated 4-Vertex Lemma ($d = 5$):** Available width is $z = h - 6p$. A $3$-vertex root tree copies a $2$-vertex tree at least $\lfloor z / 12 \rfloor$ times, giving $z_{\text{new}} \ge z + 1 + \lfloor z / 12 \rfloor > \frac{13}{12} z =: c_5 z$. Applying this to $k = \lfloor z / 18 \rfloor \ge 1$ copies (requiring $z \ge 24$, i.e., $6(p + 4) \le h$) yields
   $$z_{\text{new}} \;\ge\; 18 \sum_{i=1}^{k} c_5^i \;=\; 234(c_5^k - 1).$$
   For $h \ge 11{,}304$ and $6p \le h / 2$, we have $k \ge 314$, $h < 36(k + 1)$, $18 c_5^{314} > (36 \cdot 315)^3$, and $c_5 > (316/315)^3$, so $h_{\text{new}} > 18 c_5^k > h^3$.
2. **Simulation Invariant Eq. (6) at $d = 5$:** Under $h \ge \max\{11{,}304,\; 32 b^2 (M + 4)\}$, we still have $6((m + 2)M + 4) \le 6 \cdot \frac{9}{8} b^2 (M + 4) = 6.75\,b^2 (M + 4) < 16 b^2 (M + 4) \le h/2$, so Section 6.3 invariant preservation holds verbatim.
3. **$d = 5$ Reflected-Pass Amplification Lemma ($K \ge 2400$):** Setting $x_0 := \lfloor K / 36 \rfloor \ge 66$ and $s := x_0 + 1$:
   - *Step 1 ($p_1 = 4s$):* $z_1 \ge K - 24s \ge \frac{K}{3} - 24 \ge 776 \implies k_1 \ge 43$, $K < 54(k_1 + 3)$, $234(c_5^{43} - 1) > 108 \cdot 46$, and $\frac{234}{12} c_5^{43} > 108 \implies h_2 > 2K$.
   - *Step 2 ($p_2 = 3s$):* $z_2 > 2K - 18s > K \implies k_2 \ge \lfloor K/18 \rfloor \ge 133$, $234(c_5^{133} - 1) > 18{,}000 \cdot 134$, and $\frac{234}{12} c_5^{133} > 18{,}000 \implies h_3 > 1000 K$.
   - *Step 3 ($p_3 = 2s$):* $z_3 > 999 K \implies k_3 \ge 55 K \ge 132{,}000$; $234(c_5^{1200} - 1) > 2400^3$ and $(1201/1200)^3 < c_5 \implies h_4 > K^3 \ge 2400^3 > 11{,}304$ and $32(2x_0 + 3)^2(2x_0 + 6) \le 32(\frac{1}{18} + \frac{6}{2400})^3 K^3 < K^3 < h_4$.
   Thus $h_{\text{out}} > F_{\varphi_5(0)}(\lfloor K / 36 \rfloor)$.
4. **Verified $d = 5$ Checkpoints (`verify.py`):** Define $G_5^{(36)}(n) := \lfloor F_{\varphi_5(0)}(n)/36 \rfloor$.
   - *`BB(34)` (`F2`, $d = 5$):* 400 rounds from `[0, 5, 10, 15, 20, 25], h = 8` reach $h = 1464$ with `v[:6] = [0, 5, 10, 15, 20, 24]`; two 4-Vertex steps at $x_0 = 4$ give $k_1 = 74$, $k_2 = 4838 \implies h \gg 11{,}304$ and $h_1 > F_{\varphi_5(0)}(4) \ggg 2400$, yielding $\mathrm{BB}(34) > F_{\varphi_5(0)}(G_5^{(36)}(4))$.
   - *`BB(35)` (`F4`, $d = 5$):* 20,000 rounds from `[0, 5], h = 4` stay nonempty and reach $h = 5436$, so $K_1 \ge 5437 \ge 2400$ and $\lfloor K_1 / 36 \rfloor \ge 151$, yielding $\mathrm{BB}(35) > F_{\varphi_5(0)}(G_5^{(36)}(G_5^{(36)}(151)))$.

---

## 7. Complete Claim-to-Lean-4 Theorem Map and Scope Boundary

The three Lean 4.36.0 modules contain **`124` theorems total** (`119` public + `5` private helpers), compiling with `-DwarningAsError=true` with zero warnings, zero `sorry`, zero `native_decide`, and zero custom axioms. All **`87` major theorems** are explicitly audited by `#print axioms` at the end of [`lean/BB25_32_Proofs.lean`](lean/BB25_32_Proofs.lean) (`⊆ {propext, Classical.choice, Quot.sound}`, with `3` completely axiom-free).

### 7.1 `MacroReturnKernel.lean` (`19` theorems: `18` public + `1` private; `3` audited)

| Mathematical Claim | Lean 4 Theorems |
|---|---|
| Framed TM path length, composition, and framing | `step_length`, `path_length`, `join`, `framed` (+ private `frame1`) |
| Stepwise spatial bounds (`RunInBounds`) & exterior bit preservation | `step_in_bounds`, `framed_runInBounds`*, `runInBounds_join`, `frame_left_untouched`*, `frame_right_untouched`* |
| Block repetition & inductive sliding lemmas | `copies_length`, `copies_snoc`, `copies_reverse`, `pushR`, `pushL`, `fixedL`, `fixedR`, `slideR`, `slideL` |

### 7.2 `LPrSSMacro.lean` (`42` theorems: `39` public + `3` private; `22` audited)

| Mathematical Claim | Lean 4 Theorems |
|---|---|
| Exact `lprssMacro d` dimensions & `23 + 4d` core rule counts | `lprssMacro_length`, `lprssMacro_row_length`, `lprssMacro_rule_count`*, `lprssMacro_rule_count_d2/d3/d4`* (axiom-free; + private `countDefined_upperPhaseRows`) |
| Structural left-wall invariance directly on `lprssMacro d` | `lprssMacro_dir_polarity`*, `lprssMacro_left_wall_at_Z`*, `lprssMacro_step_preserves_validHeadPos`* |
| 2-bit direct & mirrored tape encoding identities | `encSym_length`, `encTape_append`, `encTape_length`, `encTape_copies`, `encTapeRev_append`, `encTapeRev_length`, `encTapeRev_copies` (+ private `list_split_at`, `list_set_split`) |
| Sound decidable `local(d)` core simulation checkers | `checkSimulatesDirect_sound`*, `checkSimulatesMirrored_sound`* |
| Global multi-step lifting + `min_pos >= -2` left-wall invariance | `lprss_step_sim`, `lprss_path_sim`, `lprss_path_sim_left_wall`*, `lprss_path_sim_exit_left_wall`*, `lprss_step_sim_mirrored`, `lprss_path_sim_mirrored`, `lprss_path_sim_mirrored_left_wall`*, `lprss_path_sim_mirrored_exit_left_wall`* |
| Generic all-$K \ge 2$ `J = 9` portal, reflection return, encoding bridge, & all-$K \ge 0$ framed halts | `f2_j9_portal`*, `f2_visit1_return`*, `f2_visit2_halt_all_K`*, `f4_j9_portal`*, `f4_visit_return`*, `f4_visit4_halt_all_K`*, `f2_next_pass_encCfg`, `f4_next_pass_encCfgMirrored` |
| Concrete `633`-macro-step `d = 2` Pass 1 (`[0, 2], h = 4 -> T(Z)` with `O^19`) | `pass1_d2_macro`* |
| Exact halted ones count ($\Sigma = K = h_{\text{final}} + 1$) | `countOnes_append`, `countOnes_copies`, `countOnes_f2_halt`*, `countOnes_f4_halt`* |

### 7.3 `BB25_32_Proofs.lean` (`63` theorems: `62` public + `1` private; `62` audited)

For each of the three Family 1 champions (`M` $\in$ `{lprss25_f2, lprss28_f2, lprss31_f2}`, `9` audited theorems each = `27`):
- `M_parsed`*, `M_well_formed`*, `M_sim_core`*, `M_left_wall_invariant`*, `M_pass_exit_left_wall`*, `M_boot`*, `M_j9_portal`*, `M_visit1_return`*, `M_visit2_halt`*.

For each of the three Family 2 champions (`M` $\in$ `{lprss26_f4, lprss29_f4, lprss32_f4}`, `11` audited theorems each = `33`):
- `M_parsed`*, `M_well_formed`*, `M_sim_core`*, `M_left_wall_invariant`*, `M_pass_exit_left_wall`*, `M_boot`*, `M_j9_portal`*, `M_visit1_return`*, `M_visit2_return`*, `M_visit3_return`*, `M_visit4_halt`*.

Concrete end-to-end Pass 1 + Visit 1 on `LPRSS26_F4` (`2` audited public theorems + `1` private helper):
- `lprss26_f4_blank_to_pass2_lifted`* (composes boot + lifted `pass1_d2_macro` + Visit 1),
- `lprss26_f4_blank_to_pass2_exact_1629`* (exact `1,629 = 53 + 1,421 + 155` binary steps from `0^\infty`, via private `lprss26_f4_pass1_1421`).

*(Asterisks `*` mark the `87` theorems audited via `#print axioms`.)*

### 7.4 Formalization Scope Boundary

- **Kernel-certified in Lean 4.36.0:** Verbatim `1RB`-TNF string parsing and well-formedness (`Q`, `1RB`, unique `0RZ`/`0LZ` halt), full `23 + 4d` core bisimulation (`31 / 35 / 39` rules), structural and lifted global `min_pos >= -2` left-wall invariance on arbitrary left prefixes, all 6 spotless blank-tape boots, all-$K \ge 2$ `J = 9` portal sweeps (`8K - 1` steps) and reflection laws (`8K + 3`, `8K + 5` steps), all-$K \ge 0$ framed halts with exact $\Sigma = K = h_{\text{final}} + 1$, and complete end-to-end Pass 1 + Visit 1 of `LPRSS26_F4` (`1,629` binary steps).
- **Proved mathematically + independently checked in Python (`verify.py`):** Exact table-to-Lean cross-check, strict `1RB`-TNF first-visit state ordering, exhaustive `small(d)` one-round verification (`24,858` cases across all 6 TNF tables), literal 400-round blank-tape binary checkpoints and 20,000-round `lprss_advance` continuations, exact rational arithmetic for all 4-Vertex Lemma / Section 6.3 / Theorem 3 ($K \ge 1500$) / $d = 5$ ($K \ge 2400$) inequalities, pointwise Veblen FGH monotonicity (Theorem 1.2), and hzyhhzy's Sections 3–6 LPrSS termination and Veblen simulation theorem.

---

© 2026 maxilism. Original text and proofs are licensed under CC BY 4.0. Upstream attribution and licensing boundaries are documented in [`SOURCES.md`](SOURCES.md).
