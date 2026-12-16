# Proof of the `BB(22)` and `BB(23)` Lower Bounds

**maxilism**

This document gives the complete mathematical proof of the halting and fast-growing lower bounds for our two blank-tape binary Turing machines:

- **`M22_NAT_TNF`** (`22` states, `1RB`-TNF): $\mathrm{BB}(22) \ge \Sigma(22) > f_{\varepsilon_0}\!\bigl(f_{\omega^3}(f_{\omega^2+\omega+1}(2))\bigr) \gg S(\mathrm{BB}(21))$,
- **`M23_F3_TNF`** (`23` states, `1RB`-TNF): $\mathrm{BB}(23) \ge \Sigma(23) > f_{\varepsilon_0}^3\!\bigl(f_{\omega^{\omega^3+1}}(2)\bigr)$.

Every finite machine property, 2-bit block bisimulation, blank-tape boot, initial multi-turn trajectory, reflection counter, terminal halt, all-$m \ge 3$ Tower Law 2, and all-$(a,n)$ Base-$\omega$ exit law is kernel-certified in Lean 4.36.0 (`lean/MacroReturnKernel.lean`, `lean/HydraMacro.lean`, `lean/BB22_23_Proofs.lean`). Section 7 records the exact mapping from every claim to its Lean 4 theorem and states the precise boundary between kernel-proved lemmas and pen-and-paper / exhaustively checked arguments.

---

## 1. Conventions and Ordinal Hierarchy

### 1.1 Binary Turing Machines and 2-Bit Macro Blocks

A binary ($2$-symbol) Turing machine with $Q$ working states (`A..`) starts in state `A` at integer coordinate $0$ on an all-zero two-way infinite tape. Each transition reads a bit $s \in \{0,1\}$, writes $w \in \{0,1\}$, shifts left (`L`, $-1$) or right (`R`, $+1$), and enters either a working state or the explicit halting state `Z` (counting the write and move into `Z` as the final step).

In Lean 4 (`lean/MacroReturnKernel.lean`), `Path m k c₁ c₂` asserts that machine `m` runs for exactly `k` non-halting steps inside a finite window without reading outside it; `MacroReturn.framed` proves that every `Path` lifts unchanged to any untouched left and right exteriors `pre`, `post`. Terminal halts are formalized via `haltLift m`, which redirects explicit writing halts (`next = none`) to a dead sentinel state `q = m.length` from which no further step succeeds.

The macro-machine acts on aligned 2-bit blocks representing the 4-symbol alphabet:
$$\Sigma_4 \;=\; \{\,\mathtt{.}=00,\quad \mathtt{0}=01,\quad \mathtt{\#}=10,\quad \mathtt{1}=11\,\}.$$
Here `1` (`11`) and `0` (`01`) act as opening and closing parentheses encoding ordered forests (Dyck words), `.` (`00`) is the blank block, and `#` (`10`) represents tally fuel.

### 1.2 Fast-Growing Hierarchy Conventions

We use the standard Wainer fast-growing hierarchy $(f_\alpha)_{\alpha \le \varepsilon_0}$ with canonical fundamental sequences ($\omega[n] = n$, $(\alpha + \omega^\beta)[n] = \alpha + \omega^\beta[n]$, $\omega^{\beta+1}[n] = \omega^\beta \cdot n$, $\omega^\lambda[n] = \omega^{\lambda[n]}$, and $\varepsilon_0[n] = \theta_n$ where $\theta_0 = 1$, $\theta_{k+1} = \omega^{\theta_k}$):
$$f_0(n) = n + 1, \qquad f_{\alpha+1}(n) = f_\alpha^{\,n}(n), \qquad f_\lambda(n) = f_{\lambda[n]}(n).$$
Notice that for $n = 2$,
$$f_{\omega^2}(2) = f_{\omega \cdot 2}(2) = f_{\omega+2}(2), \qquad f_{\omega^3}(2) = f_{\omega^2 \cdot 2}(2) = f_{\omega^2+\omega+2}(2).$$
For comparison with hzyhhzy's `BB(21)` exposition (`hzyhhzy/busy-beaver-results`, `bb21/README.md`), which uses $F_0(x) = x + 1$, $F_{\xi+1}(x) = F_\xi^{\,x+1}(x)$, $F_\lambda(x) = F_{\lambda[x]}(x)$, one has $f_\alpha(x) \le F_\alpha(x) \le f_\alpha(x+1)$ for all limit/successor stages relevant here (and at successor $\alpha+1$, $F_\alpha(x) \ll f_{\alpha+1}(x)$ for all $x \ge 2$). Every strict inequality proved below between `M22_NAT_TNF` and `BB(21)` holds under both conventions.

---

## 2. The 8-State 4-Symbol Dyck-Hydra Macro-Machine

Both `M22_NAT_TNF` and `M23_F3_TNF` embed the exact 8-state, 4-symbol Dyck-Hydra macro-core (`hydraMacro` in `lean/HydraMacro.lean`), whose architecture originates from hzyhhzy's `BB(20)`/`BB(21)` forest machines. Its 8 macro-states enter 2-bit blocks at fixed bit offsets (`@0` left bit, `@1` right bit):
$$G@0,\quad P@0,\quad R@1,\quad S@1,\quad B@1,\quad E@1,\quad F@0,\quad M@0.$$

| Macro | `.` (`00`) | `0` (`01`) | `#` (`10`) | `1` (`11`) |
|---|---|---|---|---|
| **`G@0`** | *(unused)* | `. R F` | `1 R L0` *(exit to counter)* | `# R P` |
| **`P@0`** | `# L S` | `1 R P` | `1 L R` | `0 R P` |
| **`R@1`** | `. R G` | `1 L R` | `# R G` | `0 L R` |
| **`S@1`** | `# L B` | `. L E` | `. L B` | `# L S` |
| **`B@1`** | `1 R G` | `1 L B` | `1 L E` | `0 L B` |
| **`E@1`** | `. R P` | `# R F` | `# R F` | `# L E` |
| **`F@0`** | `1 R M` | `1 R F` | `0 L B` | `0 R F` |
| **`M@0`** | `. L B` | *(unused)* | `1 L R` | *(unused)* |

There are **29 active macro-transitions**: 28 block-to-block transitions internal to `hydraMacro` plus the 29th rule `(G, #) -> L0`, which exits into the reflection counter.

**Proposition 2.1 (2-Bit Block Bisimulation & Base Boundary).**
1. Both `M22_NAT_TNF` (ports `m22Ports`) and `M23_F3_TNF` (ports `m23Ports`) simulate all 28 block-to-block transitions of `hydraMacro` (`m22_nat_tnf_sim28`, `m23_f3_tnf_sim28`), so by `HydraMacro.macro_path_sim` every `Path hydraMacro n c₁ c₂` lifts to a framed binary `Path` on both machines.
2. Both machines execute the 29th active rule `(G, #)` in 1 binary step into their hook entry state (`K@1` on `M22_NAT_TNF`, `m22_nat_tnf_rule29_G_hash`; `H@1` on `M23_F3_TNF`, `m23_f3_tnf_rule29_G_hash`).
3. On an empty Dyck word, `. [E:.] . #^N` executes the exact 14-step framed base-boundary transition (`m22_nat_tnf_base_boundary`, `m23_f3_tnf_base_boundary`) strictly inside 3 blocks (`bits [0..5]`), never inspecting `#^N`, and lands at `1 [L0:#] #^{N+1}`:
   $$.\,[E:\!.]\,.\,\#^N \;\xrightarrow{14\text{ binary steps}}\; 1\,[L_0:\!\#]\,\#^{N+1} \qquad (\forall\, N \ge 0).$$

---

## 3. Dyck-Hydra Semantics, Strict Descent, Even-Exit, and Tower Law 2

Every balanced Dyck word $w \in \mathcal{D}$ over `{1, 0}` represents an ordinal $\mathrm{ord}(w) < \varepsilon_0$ recursively by
$$\mathrm{ord}(\varepsilon) = 0, \qquad \mathrm{ord}(1\,u\,0) = \omega^{\mathrm{ord}(u)}, \qquad \mathrm{ord}(w_1 w_2) = \mathrm{ord}(w_1) \oplus \mathrm{ord}(w_2),$$
where $\oplus$ is the Hessenberg natural sum (commutatively merging Cantor normal form terms in non-increasing order).

### 3.1 Exact Rewrite Law & Strict Hessenberg Descent

**Theorem 3.1 (Dyck-Hydra Rewrite Semantics & Termination).** *For every nonempty balanced Dyck word $w \in \mathcal{D}$ and every $n \ge 0$, starting from `[E:.] w . #^n` (with `[E:.]` at block $0$), `hydraMacro` never visits any block $< 0$ and returns to `[E:.] w' . #^{n'}` with $w' \in \mathcal{D}$ and $\mathrm{ord}(w') < \mathrm{ord}(w)$:*
1. **Successor step ($w = u\,10$):**
   $$[E:\!.]\,u\,10\,.\,\#^n \;\longrightarrow^+\; [E:\!.]\,u\,.\,\#^{n+2}.$$
   *(For $u = (10)^a$, proved for all $a, n \ge 0$ in Lean 4 by `HydraMacro.finite_tail_step` and `HydraMacro.finite_tail_consume`.)*
2. **Limit step ($w = u\,1\,v\,10\,0^r$ with $r \ge 1$):**
   - *Phase 1 (`P` right, `S` left):* complements $w \mapsto \overline{w}$, converts the trailing `1^r .` (the $r$ closing `0`s of $w$ plus `.`) into `#^{r+1}`, erases the matching `1` of the rightmost `10` to `.`, and launches `E` leftward.
   - *Phase 2 (`E/F/B` matcher):* matches balanced pairs left of the erased `10` until locating its parent opening `1` (`0` in $\overline{w}$), restoring $v$ and initializing a cyclic shift-register queue $Q$ of length $L = |1\,v\,0|$ representing the decremented parent subtree $1\,v\,0$, fueled by `#^{n+r+1}` on the right.
   - *Phase 3 (`G/P/R/F/M/B` copier):* each `#` rotates $Q$ by one symbol and appends the popped symbol (encoded in `{\#, 1}`) to the left output buffer, producing $\lfloor (n+r+1)/L \rfloor + 1$ copies of $1\,v\,0$ (plus at most one truncated suffix repaired into strictly smaller balanced subtrees when $L \nmid (n+r+1)$), all strictly below $1\,v\,10\,0$ in Hessenberg order.
   - *Phase 4 (`S/E/B` unwind):* decodes the `{\#, 1}` buffer back to `{1, 0}` Dyck form and returns to `[E:.]` at block $0$ with $n' \in \{1, 2\}$.

Because $(\varepsilon_0, <)$ is well-founded, every evaluation $[E:\!.]\,w\,.\,\#^n$ terminates in finitely many macro-turns at $[E:\!.]\,.\,\#^N$ without ever crossing left of block $0$. We denote the resulting `#`-count by $N = G(w, n)$. (This well-foundedness argument matches hzyhhzy's forest descent proof and is also exhaustively verified in `verify.py` across all $1{,}764$ pairs $(w, n)$ with $1 \le \text{pairs} \le 6$ and $0 \le n \le 8$, plus adversarial deep/wide words.)

### 3.2 Base-$\omega$ Even-Exit Theorem (Guaranteeing $N \ge 6$)

**Theorem 3.2 (Base-$\omega$ Even-Exit Invariant).** *If $w \in \mathcal{D}$ satisfies $\mathrm{ord}(w) \ge \omega$ (equivalently, `11` occurs in $w$) and $n \ge 0$ is arbitrary, then $N = G(w, n)$ is strictly even and satisfies $N \ge 6$.*

*Proof.* Along the strictly descending chain $w = w_0 \to \dots \to w_T = \varepsilon$, there is a last limit step $w_{t^*} \to w_{t^*+1}$, after which only successor steps occur; hence $w_{t^*+1} = (10)^c$ has no `11` substring. In Phase 3 of a limit step on $w_{t^*} = u\,1\,v\,10\,0^r$, any `11` in $u$, any $r \ge 2$ (outer wrapper `1(...)0`), or any nonempty $v$ (copied subtree `1 v 0` begins with `11`) leaves `11` in $w_{t^*+1}$, a contradiction. Thus $w_{t^*} = (10)^a\,1100$ for some $a \ge 0$. By the Lean 4 kernel theorem `HydraMacro.base_omega_even_exit` (covering all $a \ge 0$ and all even or odd $n \ge 0$, lifted directly to `m22_nat_tnf_base_omega_even_exit` and `m23_f3_tnf_base_omega_even_exit`):
$$[E:\!.]\,(10)^a\,1100\,.\,\#^n \;\longrightarrow^+\; [E:\!.]\,.\,\#^{\,2(a + \lfloor n/2 \rfloor + 3)}.$$
Hence $N = 2(a + \lfloor n/2 \rfloor + 3) \ge 6$ is strictly even, and in particular $N + 1 \ge 7 \ge 3$ on every pass of `M22_NAT_TNF` and `M23_F3_TNF`. $\blacksquare$

### 3.3 Exact All-$m \ge 3$ Tower Law 2

**Theorem 3.3 (Tower Law 2 — Lean 4 Kernel-Proved $\forall m \ge 3$).** *For every $m \ge 3$ (writing $m = n + 3$), starting from a bare `#`-wall `[E:.] #^m` with $m$ blank blocks to its right, `hydraMacro` never crosses left of block $0$ and constructs the exact canonical $\omega$-tower of height $m - 2$:*
$$[E:\!.]\,\#^m \;\longrightarrow^+\; [E:\!.]\,1^{m-1} 0^{m-1}\,.\,\# \qquad \bigl(\mathrm{ord}(1^{m-1} 0^{m-1}) = \omega \uparrow\uparrow (m - 2) = \varepsilon_0[m - 2]\bigr).$$

*Proof.* Proved inductively for all $n \ge 0$ in `HydraMacro.tower2_all_m` (via `tower2_wrap`) and lifted directly via `macro_path_sim` to `m22_nat_tnf_tower2_all_m` and `m23_f3_tnf_tower2_all_m`. $\blacksquare$

---

## 4. Fast-Growing Calibration of $G(w, n)$

Direct evaluation of small Dyck words on `hydraMacro` (checked in `verify.py`) yields:
- $G(\mathtt{10}, n) = n + 2$ (`1`),
- $G(\mathtt{1100}, n) = 2\lfloor n/2 \rfloor + 6$ ($\omega$: additive $+6$),
- $G(\mathtt{110100}, n) = 6\bigl(\lfloor (n+1)/4 \rfloor + 2\bigr) \approx \tfrac{3}{2}n$ ($\omega^2 \leftrightarrow f_1$; verified $n = 0..15$),
- $G(\mathtt{11010100}, n) \approx (3/2)^{n/6}$ ($\omega^3 \leftrightarrow f_2$),
- $G(\omega^k, n) \asymp f_{k-1}$ for finite $k \ge 2$, and for every transfinite $\alpha \ge \omega$ the $-1$ shift disappears ($\sup_k (k - 1) = \omega$), so $G(\omega^\alpha, n)$ matches $f_\alpha(n)$ up to linear argument scaling once the fuel $n$ exceeds a linear threshold in $|w|$ (precisely as in hzyhhzy's simulation lemma for the same forest machine, where fuel $\ge 32(x+2)(|w|/2+4)$ suffices to simulate $F_\alpha(x)$).

### 4.1 Rigorous Lower Bound for Tower Law 2 Outputs: $G(1^m 0^m, 1) > f_{\varepsilon_0}(m - 3)$

A subtle care point arises when $m \ge 8$ is huge (for example, $m = N_2$ or $N_3$ on Passes 3 and 4 of `M23_F3_TNF`): we must verify that fuel exceeds the linear simulation threshold $\approx 4m$ **before** the full depth-$m$ tower is reduced!

Tracing `[E:.] 1^m 0^m . #` for any $m \ge 8$ (verified in `verify.py` for $m = 8, 10, 12$):
1. **Turn 1:** `[E:.] 1^m 0^m . #` reduces to a single depth-$(m-1)$ tree plus `+1` (`10`) with fuel `2`, where every level from depth $2$ to $m-1$ carries a trailing `+1` (`010`).
2. **Turn 2:** removes the outermost `+1`, giving fuel `4`.
3. **Turn 3:** splits into TWO top-level trees plus `+1` with fuel `2`:
   - `term[0]` of **full depth $m - 1$** (`ord` $> \omega \uparrow\uparrow (m-2)$), with shape `1 (1 T_{m-3} 0 10) 0`, and
   - `term[1]` = `1111110010100100100100` (a **constant depth-6** tail of length $22$ with ordinal $\omega^{\omega^{\omega^{\omega^{\omega+2}+1}+1}+1}$, frozen at depth $6$ for all $m \ge 8$ because Turn 2 only had fuel `4`).
4. **Fuel amplification before touching `inner[0]`:**
   - First, `term[1] 10 . ##` evaluates completely to fuel
     $$n_1 \;=\; G(\mathtt{111111001010010010010010}, 2) \;>\; f_{\omega^{\omega^{\omega^{\omega+2}}}}(4).$$
   - Next, `term[0] = 1 (1 T_{m-3} 0 10) 0` executes at fuel $n_1$:
     - **Case A ($n_1 \ge 8m$):** `term[0]` directly runs above the linear threshold, spawning $\ge 2$ full depth-$(m-2)$ copies inside `1(...)0`, immediately yielding $G(1^m 0^m, 1) > f_{\varepsilon_0}(m - 3)$. Note that for Pass 2 of **both** `M22_NAT_TNF` ($N_1 < f_{\omega^4}(2)$) and `M23_F3_TNF` ($N_1 < f_{\omega^{\omega^{\omega^\omega}}}(10)$), we already have $n_1 > f_{\omega^{\omega^{\omega^{\omega+2}}}}(4) \gg 8 N_1$, so Case A applies on the very first step!
     - **Case B ($n_1 < 8m$, i.e., Passes 3 and 4 of `M23_F3_TNF`):** `term[0]` preserves the **full untouched** first copy `inner[0] = 1 T_{m-3} 0` (depth $m - 2$) inside the outer `1(...)0`, and appends to its right a truncated copy `inner[1]` of depth $d_1 = \min(\lfloor n_1/2 \rfloor, m - 2) \gg 10^{100}$ plus `+1`. Evaluating `inner[1]` (before `inner[0]` is ever touched) produces $k_1 > f_{\varepsilon_0}(d_1 - 3)$ copies of `+1` inside `1 (inner[0] + (10)^{k_1}) 0`. Peeling each `+1` from the right spawns a top-level truncated tower of depth $\min(\text{fuel} + O(1), m - 2)$, applying $f_{\varepsilon_0}$ to the fuel on each peel!
       - On Pass 3 of `M23_F3_TNF` ($m = N_2 \approx f_{\varepsilon_0}(N_1) \ll f_{\varepsilon_0}(n_1)$), **just 1 peel** out of $k_1$ raises the fuel past $f_{\varepsilon_0}(n_1) \gg 8 N_2$.
       - On Pass 4 of `M23_F3_TNF` ($m = N_3 \approx f_{\varepsilon_0}^2(N_1) \ll f_{\varepsilon_0}^2(n_1)$), **just 2 peels** out of $k_1$ raise the fuel past $f_{\varepsilon_0}^2(n_1) \gg 8 N_3$.
     - Thus in every pass of both machines, the untouched full-depth tree `1 (inner[0] + ...) 0` (ordinal $> \omega \uparrow\uparrow (m-2)$) begins executing with fuel $\gg 32 \cdot 4m$, rigorously yielding:
       $$G(1^m 0^m, 1) \;>\; f_{\varepsilon_0}(m - 3).$$

---

## 5. Proof of Theorem 1: `BB(22)` Champion `M22_NAT_TNF`

**Theorem 1.** *Starting from blank tape (`A@0`), the 22-state canonical `1RB`-TNF machine `M22_NAT_TNF` halts with*
$$\mathrm{BB}(22) \;\ge\; \Sigma(22) \;\ge\; \Sigma(\mathrm{M22\_NAT\_TNF}) \;>\; f_{\varepsilon_0}\!\bigl(f_{\omega^3}(f_{\omega^2+\omega+1}(2))\bigr) \;\gg\; S(\mathrm{BB}(21)).$$

*Proof.* We trace the blank-tape execution through its four phases:

1. **Spotless Blank-Tape Boot (`t = 142`, `m22_nat_tnf_boot`):**
   Framed inside 22 blank cells (`List.replicate 22 0`), `M22_NAT_TNF` reaches state `P` (`15`, macro port `E@1`) at `t = 142`, head `h = -6`, `min_mark = -5 > h` (zero left marks anywhere on the infinite tape!), with right blocks `11110000` (exact ordinal $\omega^{\omega^\omega}$).

2. **Pass 1 Evaluation & Exact Shared-Suffix Dominance over `BB(21)` (`m22_nat_tnf_boot_to_step1`, `m22_nat_tnf_boot_to_turn5`, `bb21_seed_to_turn2`):**
   Lifting `HydraMacro.m22_seed_to_turn5` via `macro_path_sim` proves directly on `M22_NAT_TNF` that blank tape `A@0` reaches:
   - **Turn 1** (`310` macro steps): `[E:.] 11101010010010 . ##` ($\omega^{\omega^3+1} + 1$).
   - **Turn 3** (`+788` macro steps): `[E:.] 1110101000 111010011001010010 . ##` ($\omega^{\omega^3} + \omega^{\omega^2+\omega+2} + 1$).
   - **Turn 5** (`+760` macro steps):
     $$[E:\!.]\;\underbrace{\mathtt{1110101000}}_{\omega^{\omega^3}}\;\underbrace{\mathtt{11101001100100}}_{\omega^{\omega^2+\omega+1}}\;\underbrace{\mathtt{111001010010}\,.\,\#\#}_{\omega^{\omega+2}+1}.$$

   Compare this directly with hzyhhzy's `BB(21)` (`relay-21`), which boots at `t = 681` to `# [E:.] 111010010010 . ##` ($\omega^{\omega^2+1}+1$) and by `HydraMacro.bb21_seed_to_turn2` (`488` macro steps) reaches:
   - **`BB(21)` Turn 2:**
     $$\#\,[E:\!.]\;\underbrace{\mathtt{11101000}}_{\omega^{\omega^2}}\;\underbrace{\mathtt{111001010010}\,.\,\#\#}_{\omega^{\omega+2}+1}.$$

   Notice the **exact identical rightmost suffix** `111001010010 . ##`! Because `hydraMacro` never inspects prefix trees until the rightmost suffix finishes, both machines evaluate `111001010010 . ##` to the exact same integer $n_a = G(\mathtt{111001010010}, 2)$ (where $n_a > f_{\omega+1}(f_9(100)) \gg 10^{100}$; see `bb21/README.md`). At that moment:
   - `BB(21)` finishes Pass 1 with $N_1(\mathrm{BB}(21)) = G(\mathtt{11101000}, n_a) < f_{\omega^2+1}(3) < f_{\omega^2+2}(2)$ (since $n_a < f_{\omega+2}(100) \ll f_{\omega \cdot 2 + 3}(3) = f_{\omega^2}(3)$, so $G(\omega^{\omega^2}, n_a) < f_{\omega^2}(f_{\omega^2}(3)) < f_{\omega^2+1}(3)$).
   - `M22_NAT_TNF` first evaluates `11101001100100` ($\omega^{\omega^2+\omega+1}$) at fuel $n_a \gg 10^{100}$, yielding fuel $n_1 > f_{\omega^2+\omega+1}(2) \gg N_1(\mathrm{BB}(21))$, and **then** evaluates `1110101000` ($\omega^{\omega^3}$) at fuel $n_1$, yielding:
     $$N_1(\mathrm{M22\_NAT\_TNF}) \;=\; G(\omega^{\omega^3}, n_1) \;>\; f_{\omega^3}\!\bigl(f_{\omega^2+\omega+1}(2)\bigr) + 10 \;\gg\; f_{\omega^2+2}(2) \;>\; N_1(\mathrm{BB}(21)).$$
   *(Note on Turn 3: because Turn 3 has only a single copy of $\omega^{\omega^3}$ plus a tail strictly below $\omega^{\omega^3}$, the provable inner bound is $f_{\omega^3}(f_{\omega^2+\omega+1}(2))$, rather than $f_{\omega^3+1}(2) = f_{\omega^3}(f_{\omega^3}(2))$.)*

   By Theorems 3.1 and 3.2, Pass 1 terminates cleanly without crossing left of `[E:.]` at `. . . [E:.] . #^{N_1}` with $N_1 \ge 6$ strictly even.

3. **Visit 1 Reflection & Pass 2 Tower (`m22_nat_tnf_boundary_visit1`, `m22_nat_tnf_tower2_all_m`):**
   By `m22_nat_tnf_boundary_visit1` (`22` binary steps, framed strictly inside `bits [0..9]`, valid $\forall N_1 \ge 0$):
   $$.\,.\,.\,[E:\!.]\,.\,\#^{N_1} \;\xrightarrow{22\text{ steps}}\; .\,0\,.\,[E:\!.]\,\#^{N_1+1}.$$
   Since $N_1 + 1 \ge 7 \ge 3$, Theorem 3.3 (`m22_nat_tnf_tower2_all_m`) applies with zero left-crossing (leaving `. 0 .` untouched to the left):
   $$.\,0\,.\,[E:\!.]\,\#^{N_1+1} \;\longrightarrow^+\; .\,0\,.\,[E:\!.]\,1^{N_1} 0^{N_1}\,.\,\#.$$
   By Theorem 3.1, Pass 2 terminates cleanly without touching `. 0 .` at `. 0 . [E:.] . #^{N_2}`, where by Section 4.1 (Case A):
   $$N_2 \;=\; G(1^{N_1} 0^{N_1}, 1) \;>\; f_{\varepsilon_0}(N_1 - 3) \;>\; f_{\varepsilon_0}\!\bigl(f_{\omega^3}(f_{\omega^2+\omega+1}(2))\bigr).$$

4. **Visit 2 Unconditional Halt & Dominance over $S(\mathrm{BB}(21))$ (`m22_nat_tnf_boundary_visit2_halt`):**
   By `m22_nat_tnf_boundary_visit2_halt` (`20` binary steps via `haltLift`, framed strictly inside `bits [0..9]`, valid $\forall N_2 \ge 0$), `M22_NAT_TNF` halts unconditionally with exact ones count
   $$\Sigma(\mathrm{M22\_NAT\_TNF}) \;=\; N_2 + 2 \;>\; f_{\varepsilon_0}\!\bigl(f_{\omega^3}(f_{\omega^2+\omega+1}(2))\bigr).$$
   Meanwhile, `BB(21)` consumes its single left `#` (`HydraMacro.single_left_hash`) to launch `[E:.] 1 #^{N_1(\mathrm{BB}(21))+2}` $\to$ `[E:.] W_{N_1(\mathrm{BB}(21))+2} . ##` (tower height $m_B = N_1(\mathrm{BB}(21)) + 2 < f_{\omega^2+2}(2)$) and halts immediately after Pass 2 finishes. Even including the binary step overhead per macro-turn, $S(\mathrm{BB}(21)) < f_{\varepsilon_0}(m_B + c) < f_{\varepsilon_0}(f_{\omega^2+2}(2)) \ll f_{\varepsilon_0}\!\bigl(f_{\omega^3}(f_{\omega^2+\omega+1}(2))\bigr) < \Sigma(\mathrm{M22\_NAT\_TNF})$. $\blacksquare$

---

## 6. Proof of Theorem 2: `BB(23)` Champion `M23_F3_TNF`

**Theorem 2.** *Starting from blank tape (`A@0`), the 23-state canonical `1RB`-TNF machine `M23_F3_TNF` halts with*
$$\mathrm{BB}(23) \;\ge\; \Sigma(23) \;\ge\; \Sigma(\mathrm{M23\_F3\_TNF}) \;>\; f_{\varepsilon_0}^3\!\bigl(f_{\omega^{\omega^3+1}}(2)\bigr).$$

*Proof.* Adding one state to `M22_NAT_TNF`'s 1-bit reflection hook upgrades the counter at block $-2$ to a 3-state, 2-bit binary counter (`00 -> 01 -> 10 -> 11 -> Z`):

1. **Spotless Blank-Tape Boot (`t = 196`, `m23_f3_tnf_boot`):**
   Framed inside 26 blank cells, `M23_F3_TNF` reaches state `F` (`5`, macro port `E@1`) at `t = 196`, head `h = -2`, `min_mark = -1 > h` (zero left marks), with right blocks `1111100000` (exact ordinal $\omega^{\omega^{\omega^\omega}}$).

2. **Pass 1 (`m23_f3_tnf_boot_to_step1`, `m23_f3_tnf_boot_to_turn3`):**
   Lifting `HydraMacro.m23_seed_to_turn3` (`1,376` macro steps) proves directly on `M23_F3_TNF` that blank tape `A@0` reaches:
   - **Turn 1** (`506` macro steps): `[E:.] 111101010010010010 . ##` ($\omega^{\omega^{\omega^3+1}+1} + 1$).
   - **Turn 3** (`+870` macro steps):
     $$[E:\!.]\;\underbrace{\mathtt{11110101001000}}_{\omega^{\omega^{\omega^3+1}}}\;\underbrace{\mathtt{1111001010010010}\,.\,\#\#}_{\omega^{\omega^{\omega+2}+1}+1}.$$
   Evaluating the tail $\omega^{\omega^{\omega+2}+1}+1$ produces fuel $n_1 \gg f_{\omega^{\omega+2}}(2) \gg 10^{100}$ (far above the linear simulation threshold for the length-14 main term), so the main term $\omega^{\omega^{\omega^3+1}}$ evaluates to
   $$N_1 \;=\; G(\omega^{\omega^{\omega^3+1}}, n_1) \;>\; f_{\omega^{\omega^3+1}}(2) + 10.$$
   By Theorems 3.1 and 3.2, Pass 1 finishes cleanly with zero left-crossing at `. . . [E:.] . #^{N_1}` ($N_1 \ge 6$ even).

3. **Three Nested $f_{\varepsilon_0}$ Passes via the 2-Bit Counter (`m23_f3_tnf_boundary_visit{1,2,3}`, `m23_f3_tnf_tower2_all_m`):**
   Each counter visit executes inside the framed 10-bit window `bits [0..9]` (valid $\forall N_i \ge 0$), leaving the protective `.` block at `blk -1` immediately left of `[E:.]` so the counter mark at `blk -2` is completely untouched during the subsequent Hydra pass:
   - **Visit 1 (`00 -> 01`, `22` steps, `m23_f3_tnf_boundary_visit1`):**
     `. . . [E:.] . #^{N_1}` $\to$ `. 0 . [E:.] #^{N_1+1}`.
     By Theorem 3.3 (`m23_f3_tnf_tower2_all_m`) and Section 4.1 (Case A), Pass 2 evaluates `1^{N_1} 0^{N_1} . #` to `. 0 . [E:.] . #^{N_2}` with
     $$N_2 \;=\; G(1^{N_1} 0^{N_1}, 1) \;>\; f_{\varepsilon_0}(N_1 - 3) \;>\; f_{\varepsilon_0}\!\bigl(f_{\omega^{\omega^3+1}}(2)\bigr) + 10.$$
   - **Visit 2 (`01 -> 10`, `24` steps, `m23_f3_tnf_boundary_visit2`):**
     `. 0 . [E:.] . #^{N_2}` $\to$ `. # . [E:.] #^{N_2+1}`.
     Because the `.` block separates `#` from `[E:.]` and Pass 3 never crosses left of `[E:.]`, the `#` at `blk -2` is never read during Pass 3. By Theorem 3.3 and Section 4.1 (Case B, 1 peel), Pass 3 evaluates `1^{N_2} 0^{N_2} . #` to `. # . [E:.] . #^{N_3}` with
     $$N_3 \;=\; G(1^{N_2} 0^{N_2}, 1) \;>\; f_{\varepsilon_0}(N_2 - 3) \;>\; f_{\varepsilon_0}^2\!\bigl(f_{\omega^{\omega^3+1}}(2)\bigr) + 10.$$
   - **Visit 3 (`10 -> 11`, `22` steps, `m23_f3_tnf_boundary_visit3`):**
     `. # . [E:.] . #^{N_3}` $\to$ `. 1 . [E:.] #^{N_3+1}`.
     By Theorem 3.3 and Section 4.1 (Case B, 2 peels), Pass 4 evaluates `1^{N_3} 0^{N_3} . #` to `. 1 . [E:.] . #^{N_4}` with
     $$N_4 \;=\; G(1^{N_3} 0^{N_3}, 1) \;>\; f_{\varepsilon_0}(N_3 - 3) \;>\; f_{\varepsilon_0}^3\!\bigl(f_{\omega^{\omega^3+1}}(2)\bigr).$$

4. **Visit 4 Unconditional Halt (`11 -> Z`, `21` steps, `m23_f3_tnf_boundary_visit4_halt`):**
   Framed strictly inside `bits [0..9]` via `haltLift` (valid $\forall N_4 \ge 0$), `M23_F3_TNF` halts unconditionally with exact ones count
   $$\Sigma(\mathrm{M23\_F3\_TNF}) \;=\; N_4 + 2 \;>\; f_{\varepsilon_0}^3\!\bigl(f_{\omega^{\omega^3+1}}(2)\bigr). \qquad \blacksquare$$

---

## 7. Claim-to-Lean-4 Theorem Map and Scope Boundary

All `50` theorems below are compiled with Lean 4.36.0 (`-DwarningAsError=true`) and `#print axioms`-audited in `lean/BB22_23_Proofs.lean` with **zero `sorry`, zero `native_decide`, and standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`).

### 7.1 `HydraMacro` Core Theorems (`18` audited theorems in [`lean/HydraMacro.lean`](lean/HydraMacro.lean))

| Mathematical Claim | Lean 4 Theorem |
|---|---|
| Generic 2-bit block bisimulation path lifting | `HydraMacro.macro_path_sim` |
| Single-left-`#` restart law (`4` macro steps, used in `BB(21)` comparison) | `HydraMacro.single_left_hash` |
| Base-boundary macro law (`4` macro steps, $\forall N \ge 0$) | `HydraMacro.base_boundary_macro` |
| Finite-tail successor step & full consumption ($\forall c, n \ge 0$) | `HydraMacro.finite_tail_step`, `HydraMacro.finite_tail_consume` |
| Base-$\omega$ last-limit-step parity (even $n$, odd $n$, combined $\forall a, n \ge 0$) | `HydraMacro.base_omega_even`, `HydraMacro.base_omega_odd`, `HydraMacro.base_omega_even_exit` |
| All-$m \ge 3$ Tower Law 2 wrap & full theorem (`[E:.] #^m ->+ [E:.] 1^{m-1} 0^{m-1} . #`) | `HydraMacro.tower2_wrap`, `HydraMacro.tower2_all_m` |
| `BB(21)` Pass-1 seed $\to$ Turn 2 (`11101000 111001010010 . ##`, `488` steps) | `HydraMacro.bb21_seed_to_turn2` |
| `M22_NAT_TNF` seed $\to$ Turn 1 (`310`), Turn 3 (`+788`), Turn 5 (`+760`, total `1858`) | `HydraMacro.m22_step1_dominates_bb21`, `m22_turn1_to_turn3`, `m22_turn3_to_turn5`, `m22_seed_to_turn5` |
| `M23_F3_TNF` seed $\to$ Turn 1 (`506`), Turn 3 (`+870`, total `1376`) | `HydraMacro.m23_step1`, `m23_turn1_to_turn3`, `m23_seed_to_turn3` |

### 7.2 `M22_NAT_TNF` Direct Binary Theorems (`14` audited theorems in [`lean/BB22_23_Proofs.lean`](lean/BB22_23_Proofs.lean))

| Mathematical Claim | Lean 4 Theorem |
|---|---|
| `Q = 22`, all 44 slots valid, 1 halt slot, `1RB` start | `BB22_23_Proofs.m22_nat_tnf_well_formed` |
| All 29 active macro transitions (28 block-to-block + rule 29 `G:# -> K@1`) | `BB22_23_Proofs.m22_nat_tnf_sim28`, `m22_nat_tnf_rule29_G_hash` |
| Spotless blank-tape `A@0` boot (`t = 142`, framed in 22 zeros) | `BB22_23_Proofs.m22_nat_tnf_boot` |
| Framed 14-step base-boundary law ($\forall N \ge 0$) | `BB22_23_Proofs.m22_nat_tnf_base_boundary` |
| Framed Visit 1 (`8`st) & Boundary + Visit 1 (`22`st, $\forall N_1 \ge 0$) | `BB22_23_Proofs.m22_nat_tnf_visit1`, `m22_nat_tnf_boundary_visit1` |
| Framed Visit 2 HALT (`6`st) & Boundary + Visit 2 HALT (`20`st, exact $N_2+2$ ones, $\forall N_2 \ge 0$) | `BB22_23_Proofs.m22_nat_tnf_visit2_halt`, `m22_nat_tnf_boundary_visit2_halt` |
| End-to-end blank `A@0` $\to$ Turn 1 ($\omega^{\omega^3+1}+1$) & Turn 5 (shared suffix with `BB(21)`) | `BB22_23_Proofs.m22_nat_tnf_boot_to_step1`, `m22_nat_tnf_boot_to_turn5` |
| Lifted all-$m \ge 3$ Tower Law 2 & all-$(a,n)$ Base-$\omega$ Even-Exit | `BB22_23_Proofs.m22_nat_tnf_tower2_all_m`, `m22_nat_tnf_base_omega_even_exit` |
| End-to-end Visit 1 $\to$ Tower Law 2 $\to$ Visit 2 HALT (`342` steps, `8` ones) | `BB22_23_Proofs.m22_nat_tnf_small_seed_halt` |

### 7.3 `M23_F3_TNF` Direct Binary Theorems (`18` audited theorems in [`lean/BB22_23_Proofs.lean`](lean/BB22_23_Proofs.lean))

| Mathematical Claim | Lean 4 Theorem |
|---|---|
| `Q = 23`, all 46 slots valid, 1 halt slot, `1RB` start | `BB22_23_Proofs.m23_f3_tnf_well_formed` |
| All 29 active macro transitions (28 block-to-block + rule 29 `G:# -> H@1`) | `BB22_23_Proofs.m23_f3_tnf_sim28`, `m23_f3_tnf_rule29_G_hash` |
| Spotless blank-tape `A@0` boot (`t = 196`, framed in 26 zeros) | `BB22_23_Proofs.m23_f3_tnf_boot` |
| Framed 14-step base-boundary law ($\forall N \ge 0$) | `BB22_23_Proofs.m23_f3_tnf_base_boundary` |
| Framed Visits 1–3 (`8`, `10`, `8`st) & Visit 4 HALT (`7`st, $\forall N_i \ge 0$) | `m23_f3_tnf_visit1`, `visit2`, `visit3`, `visit4_halt` |
| Framed Boundary + Visits 1–4 (`22`, `24`, `22`, `21`st; Visit 4 exact $N_4+2$ ones, $\forall N_i \ge 0$) | `m23_f3_tnf_boundary_visit1`, `visit2`, `visit3`, `visit4_halt` |
| End-to-end blank `A@0` $\to$ Turn 1 ($\omega^{\omega^{\omega^3+1}+1}+1$) & Turn 3 ($\omega^{\omega^{\omega^3+1}}+\omega^{\omega^{\omega+2}+1}+1$) | `BB22_23_Proofs.m23_f3_tnf_boot_to_step1`, `m23_f3_tnf_boot_to_turn3` |
| Lifted all-$m \ge 3$ Tower Law 2 & all-$(a,n)$ Base-$\omega$ Even-Exit | `BB22_23_Proofs.m23_f3_tnf_tower2_all_m`, `m23_f3_tnf_base_omega_even_exit` |
| End-to-end Visit 3 $\to$ Tower Law 2 $\to$ Visit 4 HALT (`343` steps, `8` ones) | `BB22_23_Proofs.m23_f3_tnf_visit3_to_halt` |

### 7.4 Scope Boundary (Formalized in Lean 4 vs. Pen-and-Paper + Exhaustive Checks)

- **Kernel-certified in Lean 4:** Exact binary transition tables (cross-checked bit-for-bit against `tables/*.bbchallenge.txt` by `verify.py`), all 29 active macro transitions and multi-step 2-bit bisimulation lifting, both spotless blank-tape boots and initial multi-turn reductions (`M22_NAT_TNF` Turns 1–5; `M23_F3_TNF` Turns 1–3; `BB(21)` Turn 2 on `hydraMacro`), all framed counter transitions and terminal halts ($\forall N \ge 0$), all-$m \ge 3$ Tower Law 2, all-$(a,n)$ Base-$\omega$ even-exit, and end-to-end small-seed binary halts (`342` and `343` steps).
- **Proved mathematically + exhaustively tested in Python (`verify.py`):** General Phase 1–4 strict Hessenberg descent $< \varepsilon_0$ and zero left-crossing on arbitrary balanced Dyck words $w \in \mathcal{D}$ (exhaustively checked over all $1{,}764$ pairs for $1..6$ parenthesis pairs $\times$ $n \in \{0..8\}$ plus adversarial deep/wide trees, matching hzyhhzy's forest descent proof for the same 8×4 macro-machine), and Wainer FGH lower/upper-bound calibration of $G(w, n)$ (Section 4).

---

© 2026 maxilism. Original text and proofs are licensed under CC BY 4.0. Upstream attribution and licensing boundaries are documented in [`SOURCES.md`](SOURCES.md).
