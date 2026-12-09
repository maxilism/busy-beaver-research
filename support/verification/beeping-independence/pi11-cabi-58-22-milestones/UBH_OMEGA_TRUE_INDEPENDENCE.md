# Genuine Two-Sided Independence of `UBH_OMEGA_TRUE` Beeping Champions from Full $`\Pi^1_1\text{-CA} + \mathrm{BI}`$

maxilism · [CC BY 4.0](LICENSE)

> **Executive Summary:** Following our audit finding that the legacy `1`-`C` $`\omega`$-encoding `UBH_OMEGA_INT` (`BEEP-57`, prior `22×5`, `BB(23,4)`) suffers a linear $`D_\omega^{\mathrm{int}}`$ duplication restriction turning sibling copies of $`\omega`$ into finite `0` (leaving its exact proof-theoretic classification open and excluded from this release), we introduce **`UBH_OMEGA_TRUE`** (uniform `C^{u+2}` separator + `OCO` label for $`\omega`$), compile new multi-symbol and binary champions strictly beating `Mira-Cult`'s world records, and supply a **complete, self-contained mathematical proof of two-sided independence** from `Mira-Cult`'s exact Hilbert calculus `Pi11CABI` ($`\Pi^1_1\text{-CA} + \mathrm{BI}`$, PTO $`= \mathrm{TFBO} = \psi_0(\varepsilon_{\Omega_\omega + 1})`$).

---

## 1. Champions Summary vs. `Mira-Cult` World Records

| Target (`Π¹₁-CA + BI` = `Pi11CABI`) | Prior `Mira-Cult` WR | **Our `UBH_OMEGA_TRUE` Champion** | Shape / Arms / Beep Mode | Blank-Tape Boot (`0^∞`) *(0-idx / 1-idx steps)* | Read-Only Verification ([verify_champions_readonly.py](verify_champions_readonly.py)) |
| :--- | :--- | :--- | :---: | :--- | :--- |
| **Multi-symbol (overall)** | `B6`: `24×6`, **76 arms**, $`Q\Sigma=144`$<br>`B4`: `25×4`, **77 arms**, $`Q\Sigma=100`$ | [ms_pi11cabi_true_22x5_75arm.tbl](champions/ms_pi11cabi_true_22x5_75arm.tbl) | **`22×5`, `75` arms** ($`Q\Sigma=110`$)<br>Transition-beeper `(18, 0)` | `q00=EXP_W1` $`\to`$ BEEP #1 (`t=97` / `98`, `X#^9`) $`\to`$ `0(ω^3) #3` (`t=293` / `294`) | `1,840` $`N\le 4`$ turns + exterior `#^{1..15}` / `C^{0..5}` tests + `K=1..66,97,129` exact (`0` dormant `#`, `0` debris) |
| **Multi-symbol (`4`-sym)** | `B4`: `25×4`, 77 arms, $`Q\Sigma=100`$ | [ms_pi11cabi_true_22x4_80arm.tbl](champions/ms_pi11cabi_true_22x4_80arm.tbl) | **`22×4`, `80` arms** (**$`Q\Sigma=88`$**)<br>Transition-beeper `(18, 0)` | `q00=EXP_W1` $`\to`$ BEEP #1 (`t=3` / `4`, `#`) $`\to`$ `0(ω) #3` (`t=47` / `48`) | `1,840` unmasked + `1,380` arbitrary dormant-`#` masked $`N\le 4`$ turns + exterior `#^{1..15}` tests + `K=1..66,97,129` exact |
| **Binary (`2`-sym)** | `M59`: **`59`** trans / `M60`: **`60`** state | [bin_pi11cabi_true_Q58.tm](champions/bin_pi11cabi_true_Q58.tm) | **`58×2`, `116/116` total** (0 halts, static-BFS `1RB`-TNF)<br>**BOTH Transition `(44,0)` & State `56`** | `q0=A` (`1RB`) $`\to`$ BEEP #1 (`t=7` / `8`, `K=1`) $`\to`$ `0(0) #2` (`t=26` / `27`) $`\to`$ BEEP #2 (`t=203` / `204`, `K=8`) $`\to`$ `0(ω(ω)) #3` (`t=444` / `445`) | `60/60` F15+refl windows (`0` core beeps, `0` core visits to `{52,54,56}`, state `56` hit `2×`/round in reflector) + `1,380` masked bit-verified turns + exterior `#^{1..15}` + `K=1..66,97,129` exact |

---

## 2. The `UBH_OMEGA_TRUE` Forest-Word System

### 2.1 Syntax and Exact Encoding
A legal `UBH_OMEGA_TRUE` forest $`F`$ is a nonempty ordered sequence of labeled rooted trees in preorder `[(a_0, b_0), ... (a_{N-1}, b_{N-1})]` where:
- $`a_0 = 0`$, $`0 \le a_i \le a_{i-1} + 1`$ for all $`i \ge 1`$.
- $`b_i = 0`$ whenever $`a_i = 0`$ (all top-level roots carry label $`0`$, matching `InT0` in [BuchholzOrdinals/HydraSpec.lean#L96](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/HydraSpec.lean#L96)).
- $`b_i \in \mathbb{N} \cup \{\omega\}`$ whenever $`a_i \ge 1`$.

Its word encoding $`\mathrm{enc}(F) \in \{\mathrm{O}, \mathrm{C}\}^+`$ is:
- Root node $`(0, 0)`$ at $`i = 0`$: `O`.
- Node $`(a_i, b_i)`$ at $`i \ge 1`$ with depth drop $`u_i = a_{i-1} - a_i + 1 \ge 0`$:

  ```math
  \mathrm{C}^{u_i + 2} \cdot \mathrm{lbl}(b_i), \qquad \text{where} \quad \mathrm{lbl}(b) := \begin{cases} \mathrm{O}^{b+1} & b \in \mathbb{N}, \\ \mathrm{OCO} & b = \omega. \end{cases}
  ```

Every inter-node separator has length $`u_i + 2 \ge 2`$ (`CC` or more, e.g. $`0(0, 0)`$ has $`u_2 = 1 - 1 + 1 = 1`$, encoding as `OCCOCCCO`), while the interior `C` of `OCO` is uniquely distinguished as a **single** `C` flanked by `O`s. Crucially, unlike `UBH_OMEGA_INT`:
- $`\omega`$-nodes carry the **same uniform separator `C^{u+2}`** as finite nodes, so $`\omega`$-nodes may appear at **any** sibling position ($`u \ge 0`$).
- When Case 1 duplicates a parent $`D_\omega(b \mathbin{++} [D_0])`$, its label `OCO` is copied verbatim inside the body, so **every** extra copy decodes as **$`D_\omega(b)`$**, restoring full multiplicative Buchholz strength up to $`\mathrm{TFBO} = \psi_0(\varepsilon_{\Omega_\omega + 1})`$.

### 2.2 Operational Turn Map $`\Phi_{\mathrm{TRUE}}(w, n)`$
Let $`w \in \{\mathrm{O}, \mathrm{C}\}^+`$ be a legal encoded forest $`w_0 = \mathrm{enc}(F)`$ (ending in `O`) possibly followed by $`e \ge 0`$ trailing `C` credits ($`w = w_0 \mathrm{C}^e`$) and $`n \ge 1`$ exterior `#` marks. Stripping the $`e`$ trailing `C`s converts each into `#`, yielding effective fuel $`k := n + e \ge 1`$ and stripped core $`w_0 = \mathrm{enc}(F)`$. Write $`W(w_0, k) := |w_0| + k`$ for the **total mass**, and let $`r = (a_r, b_r)`$ be the rightmost node (leaf) of $`F`$ (index $`N - 1`$), with node label byte spans $`\mathrm{pos}[i] = [\mathrm{lo}_i, \mathrm{hi}_i)`$ inside $`w_0`$. Matches [verify_champions_readonly.py](verify_champions_readonly.py) verbatim:

- **Case 0 ($`a_r = 0`$, root `0`):** If $`N = 1`$, **HALT** with final mark count $`K_{\mathrm{out}} = k = W(w_0, k) - 1`$. If $`N > 1`$, return $`(w_0[:-1],\, k + 1)`$, deleting $`r`$'s single `O` while leaving its variable preceding separator $`\mathrm{C}^{a_{r-1}+3}`$ as trailing `C` credits converted on the next turn (exact mass conservation: $`W' = (|w_0| - 1) + (k + 1) = W`$).
- **Case 1 ($`a_r \ge 1, b_r = 0`$, non-root `0`-leaf):** Let $`p = (a_p, b_p)`$ be the nearest ancestor of $`r`$ ($`a_p = a_r - 1`$), with label start $`v := \mathrm{lo}_p`$. Note that $`r`$'s incoming separator $`\mathrm{C}^{u_r + 2}`$ has variable depth drop $`u_r = a_{r-1} - a_r + 1 \ge 0`$ (as in $`0(0, 0) \mapsto \mathrm{OCCOCCCO}`$, where $`u_r = 1`$ and the separator is `CCC`). Replacing $`r`$'s final `O` by `C` turns that separator into $`\mathrm{C}^{u_r + 3} = \mathrm{C}^{(a_{r-1} - a_p + 1) + 2}`$, the exact closing separator from depth $`a_{r-1}`$ back up to sibling depth $`a_p`$. Set $`A_0 := w_0[:v]`$ and period $`P := w_0[v:-1] \mathbin{+} \mathrm{C}`$ of length $`M := |P| = |w_0| - v`$ (note $`P[0] = \mathrm{O}`$). Starting the search at **$`s = k`$**, let $`s \ge k`$ be the least integer with $`P[s \bmod M] = \mathrm{O}`$, and return:

  ```math
  \Phi_{\mathrm{TRUE}}(w, n) \;=\; \Big(A_0 \mathbin{+} P[0] P[1] \cdots P[(M + s - 1) \bmod M],\; 1\Big),
  ```

  which writes $`M + s`$ periodic cells (extra length $`s`$, **excluding** the stopping `O` at offset $`s`$) followed by `1` exterior `#`. For example, on `OCCO` ($`0(0)`$) at $`k = 4`$, $`A_0 = \varepsilon`$, $`P = \mathrm{OCCC}`$ ($`M = 4`$), $`P[4 \bmod 4] = \mathrm{O}`$ stops immediately at $`s = 4`$, returning `OCCCOCCC` (extra length $`4`$) and `1` exterior `#`. Mass strictly increases: $`W' = (|w_0| + s) + 1 \ge |w_0| + k + 1 = W + 1`$.
- **Case 2 ($`a_r \ge 1, b_r = u + 1 \in \mathbb{N}^+`$):** Let $`q = (a_q, b_q)`$ be the nearest ancestor of $`r`$ with **finite** label $`b_q \le u`$ (exists because the root has label $`0 \le u`$, all ancestors with label $`\omega`$ or $`> u`$ are skipped). Set $`v_b := \mathrm{hi}_q`$ (immediately after $`q`$'s label), $`A_0 := w_0[:v_b]`$, and period $`P := w_0[v_b:-1]`$ of length $`M := |P| = |w_0| - 1 - v_b`$ (ending with $`r`$'s lowered label $`\mathrm{O}^{u+1}`$, so $`P`$ contains at least one `O`). Starting the search at **$`s = k + 1`$**, let $`s \ge k + 1`$ be the least integer with $`P[s \bmod M] = \mathrm{O}`$, and return:

  ```math
  \Phi_{\mathrm{TRUE}}(w, n) \;=\; \Big(A_0 \mathbin{+} P[0] P[1] \cdots P[(M + s - 1) \bmod M],\; 1\Big),
  ```

  excluding the stopping `O` at offset $`s`$, followed by `1` exterior `#`. Mass strictly increases: $`W' = (|w_0| - 1 + s) + 1 = |w_0| + s \ge |w_0| + k + 1 = W + 1`$.
- **Case 3 ($`a_r \ge 1, b_r = \omega`$):** Replace `OCO` followed by `#^k` by $`\mathrm{O}^{k+3}`$ followed by `1` exterior `#` (finite label $`d = k + 2`$, effective fuel $`1`$). Mass strictly increases: $`W' = (|w_0| - 3 + k + 3) + 1 = W + 1`$.

---

## 3. True Infinite Beeping in $`\mathbb{N}`$ (ZFC Soundness Direction)

### Lemma 3.1 (Uniform Termination of `UBH_OMEGA_TRUE` in ZFC)
Every legal configuration $`(w, n)`$ terminates in finitely many turns of $`\Phi_{\mathrm{TRUE}}`$.

**Proof.** Apply Buchholz's (1987) set-sized infinitary **tree-ordinal classes** $`T_v`$ ($`v \le \omega`$) with the modified collapsing operators $`D_v : T_\omega \to T_v`$ defined by Clauses 1 to 4 of `ordinals/ranking.md` (not naive syntactic $`\mathrm{OT}`$, which is not closed under arbitrary unsorted siblings):
1. For each $`v \le \omega`$, $`T_v`$ is the set of well-founded rooted trees with arities $`0`$, singleton, $`\mathbb{N}`$, and $`T_u`$ ($`u < v`$), ordered by usual ordinal rank $`\mathrm{height}(t) = \sup\{\mathrm{height}(t[x]) + 1\}`$, with right-recursive addition $`a + b`$ and leaves $`\Omega_0 = \mathrm{succ}(0)`$, $`\Omega_{u+1} = \sup_{T_u}(\mathrm{id}_{T_u})`$, and $`\Omega_\omega = \sup_\mathbb{N}(\{0\} \cup \{\Omega_i : i < \omega\})`$.
2. The collapsing operators $`D_v : T_\omega \to T_v`$ are defined simultaneously by well-founded recursion on $`a \in T_\omega`$: (1) $`D_v(0) = \Omega_v`$, (2) for singleton $`a = \mathrm{succ}(b)`$, $`D_v(a)`$ branches over $`\mathbb{N}`$ enumerating all finite nonempty sums $`D_{w_1}(b) + \cdots + D_{w_p}(b)`$ with $`w_1, \dots, w_p \le v`$, (3) for $`\mathbb{N}`$- or $`T_u`$-branching with $`u < v`$, $`D_v(a)[x] = D_v(a[x])`$, (4) for $`T_u`$-branching with $`u \ge v`$, $`D_v(a)`$ branches over $`\mathbb{N}`$ with children $`D_v(a[z_m])`$ ($`m \ge 0`$, $`z_0 \in \{0\} \cup \{\Omega_i : i \le u\}`$, $`z_{i+1} = D_u(a[z_i]) \in T_u`$).
3. Interpreting each labeled node $`(v, c)`$ by $`D_v(\llbracket c \rrbracket)`$ and each ordered forest by right-recursive sum places every legal `UBH_OMEGA_TRUE` forest $`F`$ in $`T_0`$ without any sibling-ordering requirement. As proved in `ordinals/ranking.md`, deleting a rightmost leaf, lowering a rightmost leaf (including stopping a partial copy inside `OCO` at its first `O`, leaving `O` = finite label `0 < ω`), and right-truncating any preorder word (stripping trailing `C` credits) are all non-increasing on $`\mathrm{height}(\llbracket F \rrbracket)`$.
4. Every continuing turn of $`\Phi_{\mathrm{TRUE}}`$ equals an immediate proper-subtree move followed by right truncation: Case 0 takes the unique child of the forest sum, Case 1 applies Clause 2 with the uniform list $`(v, \dots, v)`$ (for both $`v < \omega`$ and $`v = \omega`$, since `OCO` preserves label $`\omega`$ on every copy, with the variable delimiter $`\mathrm{C}^{u_r+3}`$ placing every subsequent copy at sibling depth $`a_p`$), Case 2 applies Clause 4 at the nearest finite ancestor $`q = D_{v_0}`$ ($`v_0 \le u`$) with $`z_0 = \Omega_u`$ and $`m = h - 1`$ covering all emitted periods, Case 3 picks the $`\Omega_{k+2}`$-branch of $`\Omega_\omega`$.

Hence $`\mathrm{height}(\llbracket F \rrbracket)`$ strictly decreases in $`\mathrm{On}`$ on every continuing turn, so every legal run terminates in ZFC. $`\blacksquare`$

---

### Definition 3.1 (Arbitrary-Mask Legal Turn Boundary)
For any legal forest word $`w_0 = \mathrm{enc}(F) \in \{\mathrm{O}, \mathrm{C}\}^+`$, trailing credits $`e \ge 0`$, exterior fuel $`n \ge 1`$, and **dormant-`#` mask** $`D \subseteq \{i < |w_0| : w_0[i] = \mathrm{O}\}`$, write $`L := |w_0| + e`$ and define the **masked legal turn-boundary configuration** $`\mathcal{C}(w_0, e, n, D)`$ as the tape where:
- cells $`0 \le i < |w_0|`$ hold `#` if $`i \in D`$ and $`w_0[i]`$ otherwise,
- cells $`|w_0| \le i < L`$ hold `C` (trailing credits),
- cells $`L \le i < L + n`$ hold `#` (exterior fuel marks),
- all cells $`i < 0`$ and $`i \ge L + n`$ hold blank `.`,
- the head sits at cell $`L - 1`$ in control state `S0` (for binary `58×2`: 2-bit block encoding `C2 = ['00', '01', '10', '11']` for `. O, C, #` with cell $`c`$ at bits $`\{2c, 2c+1\}`$, head at odd bit $`2(L - 1) + 1`$, port `S0:1`).

On `ms_pi11cabi_true_22x5_75arm` we enforce the **clean-tape invariant** $`D = \emptyset`$ (zero interior `#`, zero `X`). On `ms_pi11cabi_true_22x4_80arm` and `bin_pi11cabi_true_Q58`, **$`D \subseteq \{i < |w_0| : w_0[i] = \mathrm{O}\}`$ is completely arbitrary** (any subset of `O`-positions inside $`w_0`$ may hold dormant `#`).

---

### Lemma 3.2 (Uniform All-Word, All-Mask Core Refinement & All-$`K`$ Reflection, Native `22×5` and `22×4`)
Let $`M`$ be either **`ms_pi11cabi_true_22x5_75arm`** ([champions/ms_pi11cabi_true_22x5_75arm.tbl](champions/ms_pi11cabi_true_22x5_75arm.tbl), `22×5`, `75` arms, alphabet `['.', 'C', 'O', '#', 'X']`, start `q00 = EXP_W1`, beep `(18, 0) = S1(.)`) or **`ms_pi11cabi_true_22x4_80arm`** ([champions/ms_pi11cabi_true_22x4_80arm.tbl](champions/ms_pi11cabi_true_22x4_80arm.tbl), `22×4`, `80` arms, alphabet `['.', 'O', 'C', '#']`, start `q00 = EXP_W1`, beep `(18, 0) = S1(.)`).

#### Part A: Uniform Core Refinement (Every Legal Forest Word, Arbitrary Valid Mask, Arbitrary Fuel $`n \ge 1`$)
Starting from $`\mathcal{C}(w_0, e, n, D)`$ (with $`D = \emptyset`$ on `22×5`, and **arbitrary** $`D \subseteq \{i < |w_0| : w_0[i] = \mathrm{O}\}`$ on `22×4`), $`M`$ executes zero undefined transitions and zero premature visits to any of its $`6`$ reflector slots on `.`, and terminates the turn in finitely many steps in:
- if $`N = 1`$ (Case 0 HALT): state `S1` (beep `(18, 0)`) at cell `-1` on exact tape `X #^k` (`22×5`) or `. #^k` (`22×4`, `#` at `1..k`), where $`k = n + e`$,
- if $`N > 1`$: the exact next masked legal turn boundary $`\mathcal{C}(w', 0, n', D')`$ where $`(w', n') = \Phi_{\mathrm{TRUE}}(w_0 \mathrm{C}^e, n)`$ and $`D' = \emptyset`$ (`22×5`) or $`D' \subseteq \{i < |w'| : w'[i] = \mathrm{O}\}`$ (`22×4`).

**Proof (Phase-by-Phase Invariant Directly From the Frozen Transition Tables).** Write $`\square`$ for the gap symbol (`X` on `22×5`, `.` on `22×4`).

- **Phase 0 (Credit Stripping & Rightmost-Leaf Dispatch: `S0 -> S1 -> S2`).**
  1. `S0(C) -> # L S0` runs $`e`$ times across cells $`|w_0| \dots L - 1`$, converting $`\mathrm{C}^e`$ into `#^e` and placing the head at cell $`|w_0| - 1`$ (the rightmost `O` of $`w_0`$, possibly `#` on `22×4`) immediately left of exterior marks `#^k` ($`k = n + e \ge 1`$).
  2. `S0(O) -> □ L S1` (and `S0(#) -> . L S1` on `22×4`) erases cell $`|w_0| - 1`$ to $`\square`$ and steps left into `S1`.
  3. **If $`N = 1`$:** cell $`|w_0| - 1 = 0`$, so `S1` arrives at cell `-1` reading `.`, emitting beep `(18, 0)` on exact `X #^k` (`22×5`) or `. #^k` (`22×4`) with zero earlier visits to reflector slots.
  4. **If $`N > 1`$ and $`b_r = \omega`$ (Case 3):** $`w_0`$ ends in `OCO` at cells $`|w_0|-3..|w_0|-1`$, so `S1` arrives at the internal `C` (cell $`|w_0|-2`$). `S1(C) -> C L S2` steps onto cell $`|w_0|-3`$ (`O`, or `#` on `22×4`), `S2(O/#) -> O R EXP_W1` heals cell $`|w_0|-3`$ to `O`, `EXP_W1(C) -> O R EXP_W1` turns `C -> O`, `EXP_W1(□) -> O R EXP_W2` turns $`\square \to \mathrm{O}`$, `EXP_W2(#) -> O R EXP_W2` sweeps right $`k`$ cells turning `#^k -> O^k`, and `EXP_W2(.) -> # L S0` writes `#` at $`|w_0| + k`$ and enters `S0` at $`|w_0| + k - 1`$. The output word is $`w_0[:-3] \mathrm{O}^{k+3}`$ with `1` exterior `#`, untouched cells $`< |w_0| - 3`$ retain their valid subset mask $`D \cap [0, |w_0|-3)`$, and all newly written cells are clean `O`. Exact Case 3.
  5. **If $`N > 1`$ and $`b_r \in \mathbb{N}`$ (Cases 0, 1, 2):** `S1(O/#) -> □ L S1` runs $`b_r`$ steps leftward, erasing the entire rightmost leaf $`\mathrm{O}^{b_r+1}`$ (healing/erasing any dormant `#`s inside it) to the exact gap $`\square^{b_r+1}`$ and hitting the rightmost `C` of separator $`\mathrm{C}^{u_r+2}`$ ($`u_r = a_{r-1} - a_r + 1 \ge 0`$). Since $`u_r + 2 \ge 2`$, `S1(C) -> C L S2` and `S2(C) -> C L M` skip the rightmost two `C`s and enter `M` at the rightmost of the remaining $`u_r`$ `C`s (or at the rightmost `O/#` of node $`r - 1`$ if $`u_r = 0`$).

- **Phase 1 (Leftward Ancestor Search, Telescoping Depth-Debt Invariant & Dormant-`#` Healing).**
  At entry to `M` from the left of node $`j \in \{1, \dots, r\}`$ (initially $`j = r`$), the remaining $`u_j = a_{j-1} - a_j + 1`$ `C`s of $`\mathrm{sep}(j)`$ are converted into `#`s by `M(C) -> # L M`. Then `M(O/#) -> O L M_O` enters `M_O` on node $`i = j - 1`$, healing `# -> O`.
  - **Healing Sweep (`M_O / M_C`):** On `O` or `#`, `M_O(O/#) -> O L M_O` heals every symbol of node $`i`$'s label to clean `O` while moving strictly left. On `C`, `M_O(C) -> C L M_C`: if that `C` is the internal `C` of `OCO`, its left neighbor is `O/#` and `M_C(O/#) -> O L M_O` heals it and resumes `M_O`, if it is the rightmost `C` of $`\mathrm{sep}(i)`$ (`CC`), its left neighbor is `C` and `M_C(C) -> C R P0`, `P0(C) -> C R P0` steps onto cell $`\mathrm{lo}_i`$ (just healed to clean `O`). If $`i = 0`$ (leftmost root), `M_O` reaches cell `-1` (`.`) and `M_O(.) -> . R P0` steps onto cell $`0`$ (just healed to clean `O`). In both cases `P0(O) -> # R F` installs a single anchor `#` at $`\mathrm{lo}_i`$ and launches `F` rightward.
  - **Clean Suffix & Telescoping Invariant:** By induction on decreasing candidate index $`i = r - 1, r - 2, \dots`$:
    1. Every cell strictly between $`\mathrm{lo}_i`$ and the gap $`\square^{b_r+1}`$ has been swept by `M_O` (or already cleaned by `F`/`B`), so it contains **zero dormant `#`s**, the ONLY `#`s strictly between $`\mathrm{lo}_i`$ and the gap are the $`\#_i`$ currently outstanding depth-debt `#`s from separators.
    2. Starting from node $`r`$ (or later from a rejected ancestor $`q`$ of depth $`a_{\mathrm{tgt}}`$), the count of outstanding depth-debt `#`s at candidate $`i`$ satisfies

       ```math
       \#_i \;=\; a_i - a_{\mathrm{tgt}} + 1.
       ```

       *Base ($`i = \mathrm{tgt} - 1`$):* `M` writes $`u_{\mathrm{tgt}} = a_{\mathrm{tgt}-1} - a_{\mathrm{tgt}} + 1`$ `#`s. *Step ($`i \to i - 1`$ while $`\#_i \ge 1`$):* `F` scans strictly right across clean `{O, C}` to the leftmost debt `#`, executes `F(#) -> C L B` (cancelling `1` `#` back to `C`), `B` scans strictly left across clean `{O, C}` to anchor `#` at $`\mathrm{lo}_i`$, `B(#) -> O L SKIP_O` heals $`\mathrm{lo}_i`$ to `O`, and (if $`i > 0`$) `SKIP_O(C) -> C L S2`, `S2(C) -> C L M` adds $`u_i = a_{i-1} - a_i + 1`$ debt `#`s from $`\mathrm{sep}(i)`$. Hence $`\#_{i-1} = (\#_i - 1) + (a_{i-1} - a_i + 1) = a_{i-1} - a_{\mathrm{tgt}} + 1`$.
  - Because $`a_{i-1} \ge a_i - 1`$ in every preorder forest, $`\#_i`$ drops by at most $`1`$ per leftward candidate step and therefore **cannot jump over $`0`$**:
    - **Case 0 ($`a_r = 0`$, $`N > 1`$):** Here $`a_{\mathrm{tgt}} = 0`$, so $`\#_i = a_i + 1 \ge 1`$ for all $`i \ge 0`$. At $`i = 0`$ ($`\#_0 = 1`$), `F` cancels the final `#` (restoring all $`a_{r-1}+3`$ `C`s of $`\mathrm{sep}(r)`$), `B` heals cell `0` to `O` and steps onto cell `-1` (`.`) in `SKIP_O`, `SKIP_O(.) -> . R P` sweeps right across clean $`w_0[:-1]`$ to the 1-cell gap $`\square`$ at $`|w_0| - 1`$, and `P(□) -> # L S0` exits at $`\mathcal{C}(w_0[:-1], 0, k + 1, \emptyset)`$ (exact Case 0, zero dormant `#`s).
    - **Cases 1 & 2 ($`a_r \ge 1`$):** Since $`a_0 = 0 < a_{\mathrm{tgt}}`$, $`\#_i`$ hits $`0`$ at the **exact nearest ancestor** $`p < \mathrm{tgt}`$ with $`a_p = a_{\mathrm{tgt}} - 1`$, launching `F` rightward with zero `#`s strictly between anchor $`\mathrm{lo}_p`$ and gap $`\square^{b_r+1}`$.

- **Phase 2 (Candidate Ancestor Test: Case 1 Accept vs. Case 2 Comparison & Climbing).**
  With $`\#_q = 0`$ at ancestor $`q`$, `F` sweeps strictly right across clean `{O, C}` to the leftmost cell of the gap $`\square^{b_r+1}`$.
  - **Case 1 ($`b_r = 0`$, 1-cell gap $`\square`$ immediately followed by `#^k`):**
    `F(□) -> O R G` steps onto `#` at $`|w_0|`$, `G(#) -> # L SKIP_O` steps back to `O` at $`|w_0|-1`$, `SKIP_O(O) -> □ L CHK_1B` restores $`\square`$ and steps onto the rightmost `C` of $`\mathrm{sep}(r)`$ at $`|w_0|-2`$, `CHK_1B(C) -> C R P0` recognizes Case 1, `P0(□) -> C R P0` overwrites the gap with `C` (forming exact period $`P = w_0[\mathrm{lo}_p:-1] \mathbin{+} \mathrm{C}`$ of length $`M = |w_0| - \mathrm{lo}_p`$), and `P0(#) -> O L R` overwrites cell $`|w_0|`$ (`#`) with `O` $`= P[0]`$ (leaving `#^{k-1}` at $`|w_0|+1..|w_0|+k-1`$). `R` sweeps strictly left across clean `{O, C}` to anchor `#` at $`\mathrm{lo}_p`$, where `R(#) -> O R G` restores $`\mathrm{lo}_p`$ to `O` and enters Phase 3 at `src = lo_p + 1`, `dst = |w_0| + 1` (offset `dst - src = M`, copy step $`j = 1`$).
  - **Case 2 ($`b_r \ge 1`$, gap $`\square^{b_r+1}`$ of length $`\ge 2`$):**
    Within candidate ancestor $`q`$, let $`j \ge 1`$ count marked `#`s at $`\mathrm{lo}_q \dots \mathrm{lo}_q + j - 1`$, $`t = j - 1`$ count `O`s filled at the left of the gap, and $`g = (b_r + 1) - t \ge 1`$ be the remaining gap length. Initially $`j = 1, t = 0, g = b_r + 1 \ge 2`$.
    - *While $`g \ge 2`$:* `F(□) -> O R G` fills one gap cell with `O`, `G(□) -> □ L L_CMP` sees the second $`\square`$ and sweeps strictly left across clean `{O, C}` to the rightmost `#` of $`q`$ (at $`\mathrm{lo}_q + j - 1`$), and `L_CMP(#) -> # R CHK_NEXT` inspects cell $`\mathrm{lo}_q + j`$ (already clean, strictly left of the gap):
      - **(`O`):** `CHK_NEXT(O) -> # R F` increments $`j \mapsto j + 1`$ ($`t \mapsto t + 1, g \mapsto g - 1`$) and repeats (strict progress in $`j \le b_r + 1`$).
      - **(`C` then `O`, $`q`$ has label $`\omega`$, REJECT):** `CHK_NEXT(C) -> C R EXP_W2`, `EXP_W2(O) -> O R GO_UNDO` sweeps right to remaining gap $`\square`$, `GO_UNDO(□) -> □ L UNDO_GAP` and `UNDO_GAP(O) -> □ L UNDO_GAP` restore the full gap $`\square^{b_r+1}`$ until hitting `C` of $`\mathrm{sep}(r)`$, `UNDO_GAP(C) -> C L B` sweeps left to $`q`$'s single `#` at $`\mathrm{lo}_q`$, `B(#) -> O L SKIP_O` heals it to `O`. Since $`\omega`$-nodes never sit at depth $`0`$, cell $`\mathrm{lo}_q - 1`$ is `C` of $`\mathrm{sep}(q)`$ (`CC`), so `SKIP_O(C) -> C L S2`, `S2(C) -> C L M` invokes Phase 1 to climb to $`q`$'s nearest ancestor (strictly decreasing $`a_q`$).
      - **(`C` then `C`, $`q`$ has finite label $`b_q = j - 1 < b_r`$, ACCEPT):** `CHK_NEXT(C) -> C R EXP_W2`, `EXP_W2(C) -> C R FILL_O` sweeps right turning all remaining $`g`$ cells of $`\square^g`$ into `O`s (restoring $`\mathrm{O}^{b_r+1}`$), hits `#` at $`|w_0|`$, executes `FILL_O(#) -> # L EXP_W1` and `EXP_W1(O) -> # L R`, turning cell $`|w_0| - 1`$ into `#` (lowering $`r`$'s label to $`\mathrm{O}^{b_r}`$ and forming exterior `#^{k+1}` at $`|w_0|-1..|w_0|+k-1`$). `R` sweeps strictly left across clean `{O, C}` (exact period $`P = w_0[\mathrm{hi}_q : |w_0|-1]`$, length $`M = |w_0| - 1 - \mathrm{hi}_q`$) to $`q`$'s rightmost `#` at $`\mathrm{hi}_q - 1`$, where `R(#) -> O R G` restores $`\mathrm{hi}_q - 1`$ to `O` and enters Phase 3 at `src = hi_q`, `dst = |w_0| - 1` (`dst - src = M`, copy step $`j = 0`$, any $`b_q`$ remaining `#`s on $`q`$'s label at $`\mathrm{lo}_q \dots \mathrm{hi}_q - 2`$ sit strictly left of `src`, untouched by Phase 3, forming valid dormant `#`s at `O`-positions on `22×4` and cleaned by `CLN` on `22×5`).
    - *If $`g = 1`$ ($`j = b_r + 1`$, so $`b_q \ge b_r`$, REJECT):* `F(□) -> O R G`, `G(#) -> # L SKIP_O`, `SKIP_O(O) -> □ L CHK_1B` steps onto cell $`|w_0| - 2`$, which holds `O` (since $`b_r \ge 1`$ means $`t = b_r \ge 1`$ `O`s were filled). `CHK_1B(O) -> □ L UNDO_GAP` restores the full gap $`\square^{b_r+1}`$, `UNDO_GAP(C) -> C L B` scans to $`q`$'s rightmost `#`, and `B(#) -> O L SKIP_O` + `SKIP_O(#) -> O L SKIP_O` heal all $`b_r + 1`$ `#`s of $`q`$ back to `O`. Since $`b_q \ge b_r \ge 1`$, $`q`$ cannot be at depth $`0`$, so cell $`\mathrm{lo}_q - 1`$ is `C` of $`\mathrm{sep}(q)`$ (`CC`), and `SKIP_O(C) -> C L S2 -> M` climbs to $`q`$'s nearest ancestor. Because root `(0, 0)` has $`b_0 = 0 < b_r`$, Phase 2 terminates in $`\le a_r`$ ancestor climbs at the exact nearest ancestor $`q`$ with finite $`b_q < b_r`$.

- **Phase 3 (Periodic Copy Loop & Legal Turn-Boundary Return).**
  At shuttle index $`j`$ ($`j \ge 1`$ in Case 1 with $`s_0 = k`$, $`j \ge 0`$ in Case 2 with $`s_0 = k + 1`$), `G` sits at `src = src_0 + j` holding $`P[j \bmod M] \in \{\mathrm{O}, \mathrm{C}\}`$, `dst = src + M` holds `#` (if $`j < s_0`$) or `.` (if $`j \ge s_0`$), and cells strictly between `src` and `dst` are clean `{O, C}`:
  - If `P[j mod M] = C`: `G(C)` writes `.` at `src` and sends `F_CP` (`F` on `22×5`) right across `{O, C}` to `dst` (`#` or `.`), which writes `C` at `dst` and sends `R` (`B` on `22×5`) left to `.` at `src`, restoring `C` and entering `G` at `src + 1`.
  - If `P[j mod M] = O` and $`j < s_0`$ (`dst` holds `#`): `G(O) -> # R P` writes `#` at `src`, `P(#) -> O L R` writes `O` at `dst`, and `R(#) -> O R G` restores `O` at `src` and enters `G` at `src + 1`.
  - Each continuing shuttle strictly increments `src` and `dst` by $`+1`$. After $`j`$ reaches $`s_0`$, all exterior `#`s are consumed and `dst` sits on blank `.`, because $`P`$ contains at least one `O`, within $`< M`$ additional shuttles `j` reaches the **least** $`s \ge s_0`$ with $`P[s \bmod M] = \mathrm{O}`$, where `G(O) -> # R P` hits `.` at `dst`:
    - On `22×4`: `P(.) -> # L S0` writes `#` at `dst` and enters `S0` at `dst - 1` (leaving valid dormant `#`s strictly at `O`-positions: any untouched mask left of `src_0`, at most $`b_q`$ `#`s on $`q`$'s label, and `1` `#` at `src_0 + s`).
    - On `22×5`: `P(.) -> X L CLN` sweeps left to cell `-1` healing every `#` back to `O`, `CLN(.) -> . R P` sweeps right to `X` at `dst`, and `P(X) -> # L S0` restores a 100% clean tape ($`D' = \emptyset`$).
  - **Zero Premature Reflector Visits:** By direct inspection of Phases 0 to 3, the $`6`$ reflector slots on `.`, `{S1, CHK_1B, CHK_NEXT, EXP_W1, FILL_O, P0}` on `22×5`, and `{S1, M_C, CHK_1B, S2, UNDO_GAP, L_CMP}` on `22×4`, are NEVER entered on `.` when $`N > 1`$ (every entry to `CHK_1B`, `CHK_NEXT`, `EXP_W1`, `FILL_O`, `P0`, `M_C`, `S2`, `UNDO_GAP`, `L_CMP` in Phases 0 to 3 reads an interior word/gap/mark symbol, never blank `.`, except `EXP_W1(.)` in `22×4` Case 3 which is a core arm and not a reflector slot).

#### Part B: Algebraic All-$`K`$ Reflection ($`\forall K \ge 1`$) and Blank-Tape Boot (`0^∞`)
1. **`ms_pi11cabi_true_22x5_75arm`:** From `S1(.)` at cell `-1` on `X #^K` (`#` at `1..K`, any $`K \ge 1`$), the 6-arm reflector chain `S1(.) -> O L CHK_1B` (BEEP `(18, 0)`), `CHK_1B(.) -> C L CHK_NEXT`, `CHK_NEXT(.) -> O L EXP_W1`, `EXP_W1(.) -> C L FILL_O`, `FILL_O(.) -> C L P0`, `P0(.) -> # R FILL_O` writes `# C C O C O` at `-6..-1`, `FILL_O` turns `X -> O` at `0` and hits `#` at `1`, `FILL_O(#) -> # L EXP_W1` and `EXP_W1(O) -> # L R` turn cell `0` to `#` (yielding `#^{K+1}` at `0..K`), `R` returns to `#` at `-6` and executes `R(#) -> O R G`, entering Phase 3's exact copier at `O [G@C] C O C O #^{K+1}` (period `CCOCO`, length `5`, copy fuel $`K + 1`$). Writing $`K + 1 = 5m + r`$ ($`m = \lfloor (K + 1)/5 \rfloor`$, $`r \in \{0..4\}`$), the first eligible `O` at offset $`s \ge K + 1`$ occurs at $`s = 5m + 2`$ ($`r \in \{0, 1, 2\}`$, launching $`U_m = 0(\omega^{m+1})`$ + `CC` + `#`, fuel `3`) or $`s = 5m + 4`$ ($`r \in \{3, 4\}`$, launching $`U_m(0) = 0(\omega^{m+1}(0))`$ + `C` + `#`, fuel `2`), cleaned by `CLN` to $`D' = \emptyset`$ with exactly `1` beep. From blank tape (`q00 = EXP_W1`), literal simulation hits BEEP #1 at 0-idx `t = 97` (`1`-idx `98`) on exact `X #^9` ($`K_1 = 9`$) and launches $`U_2 = 0(\omega^3) \#^3`$ at `t = 293` (`294`).
2. **`ms_pi11cabi_true_22x4_80arm`:** From `S1(.)` at cell `-1` on `. #^K` (`#` at `1..K`, any $`K \ge 1`$), the 6-arm reflector chain `S1(.) -> . R M_C` (BEEP `(18, 0)`), `M_C(.) -> C L CHK_1B`, `CHK_1B(.) -> O L S2`, `S2(.) -> C L UNDO_GAP`, `UNDO_GAP(.) -> C L L_CMP`, `L_CMP(.) -> # R P` writes `# C C O C` at `-4..0`, `P` scans right to `#` at `1`, `P(#) -> O L R` writes `O` at `1` (leaving `#^{K-1}` at `2..K`), `R` scans left to `#` at `-4` and executes `R(#) -> O R G`, entering Phase 3's exact copier at `O [G@C] C O C O #^{K-1}` (period `CCOCO`, length `5`, copy fuel $`K - 1`$). Writing $`K - 1 = 5q + r`$ ($`q = \lfloor (K - 1)/5 \rfloor`$, $`r \in \{0..4\}`$), the copier emits `1` beep and enters `S0` on $`U_q = 0(\omega^{q+1}) \#^3`$ ($`r \in \{0, 1, 2\}`$) or $`U_q(0) = 0(\omega^{q+1}(0)) \#^2`$ ($`r \in \{3, 4\}`$) with 1 valid dormant `#`. From blank tape (`q00 = EXP_W1`), literal simulation hits BEEP #1 at 0-idx `t = 3` (`4`) on `#` ($`K_1 = 1`$, `h - lo = -2`) and launches $`U_0 = 0(\omega) \#^3`$ at `t = 47` (`48`).
3. **Infinite Transition-Beeping in $`\mathbb{N}`$:** By Lemma 3.1 + Parts A & B, every round $`b \ge 1`$ terminates with $`K_{b+1} > K_b`$ and emits exactly one transition beep `(18, 0)`. *(Note: Native state `18` (`S1`) also executes on nonblank reads inside core rounds, e.g. at `t = 79` on `22×5` and `t = 50` on `22×4`, so `22×5` and `22×4` are transition-beepers, whereas binary `58×2` below is both a transition-beeper and a state-beeper.)* $`\blacksquare`$

---

### Lemma 3.2(b) (Uniform All-Word, All-Mask Core Refinement & All-$`K`$ Reflection, Binary `58×2` `bin_pi11cabi_true_Q58`)
For **`bin_pi11cabi_true_Q58`** ([champions/bin_pi11cabi_true_Q58.tm](champions/bin_pi11cabi_true_Q58.tm), [champions/bin_pi11cabi_true_Q58.json](champions/bin_pi11cabi_true_Q58.json), `58×2`, `116/116` total, `0` halts, static-BFS `1RB`-TNF, beep transition `(44, 0) = (t, 0)`, reflector-only states `{52, 54, 56}`, beep state `56`):

1. **Certified 60-Window Block Semantics & Exact Alignment Invariant:**
   The 2-bit block encoding `C2 = ['00', '01', '10', '11']` represents logical symbols `.`, `O`, `C`, `#` at bit pairs $`\{2c, 2c+1\}`$ ($`c \in \mathbb{Z}`$). All `60` windows of the `sf1` F15+reflector profile ([packed/sf1_beeper_Q58_cert.json](packed/sf1_beeper_Q58_cert.json)) are literally verified on the frozen `58×2` bit table in [verify_champions_readonly.py](verify_champions_readonly.py):
   - Every left-entry port `*:0` enters at even bit $`2c`$ (`entry = "left"`), and every right-entry port `*:1` enters at odd bit $`2c + 1`$ (`entry = "right"`).
   - Every window with `out = "left"` exits at odd bit $`2(c_{\mathrm{lo}} - 1) + 1`$ in a `*:1` port, and every window with `out = "right"` exits at even bit $`2(c_{\mathrm{hi}} + 1)`$ in a `*:0` port, inductively preserving 2-bit block alignment and leaving all cells strictly outside `[c_lo, c_hi]` untouched.
   - Every one of the `59` core windows executes **`0` occurrences of `(44, 0)`** and **`0` visits to `{52, 54, 56}`**.
   - The `60`-th (reflector) window (`Win 3`: `S1:1` on `....#` at cells `-3..1`, head at cell `-1`) executes in `15` bit-steps strictly inside cells `[-3, 1]`, executes `(44, 0)` **once** (at local step `2`), visits state **`56` twice** (at local steps `10` and `12`, i.e. beep offsets `+8` and `+10`), writes `#CCOC` at `-3..1`, and exits right to `P:0` at cell `2`.

2. **Uniform All-Word, All-Mask Window Composition Proof:**
   Starting from ANY masked legal turn boundary $`\mathcal{C}(w_0, e, n, D)`$ ($`D \subseteq \{i < |w_0| : w_0[i] = \mathrm{O}\}`$ arbitrary, $`e \ge 0`$, $`n \ge 1`$), the `59` core windows compose identically to Phases 0 to 3 of Lemma 3.2 (with $`\square = \texttt{.}`$):
   - *Phase 0 (`S0:1`, `S1:1`, `EXP_W2:0`):* `Win 0` strips $`\mathrm{C}^e \to \#^e`$, `Wins 1–2` erase $`|w_0|-1`$ (`O/# -> .`) into `S1:1`, `Wins 4–5` erase the remaining `O/#`s of $`r`$.
     - If $`N = 1`$: cell `0` is `.`, cells `< 0` are `.`, and cell `1` is `#` ($`k \ge 1`$), so `S1:1` at cell `-1` sees exact `....#` $`\implies`$ **`Win 3` (Reflector)** fires.
     - If $`N > 1`$ and $`b_r = \omega`$: at the internal `C` (cell $`|w_0|-2`$), cell $`|w_0|-3 \in \{\mathrm{O}, \#\}`$ and cell $`|w_0|-1 = \texttt{.}`$, matching **`Win 7` (`OC. -> OOO`, `EXP_W2:0`)** or **`Win 8` (`#C. -> OOO`, `EXP_W2:0`)**, then `Win 58` (`EXP_W2:0` on `# -> #`, right) crosses all $`k`$ `#`s (leaving them as valid dormant `#`s inside the rightmost leaf $`\mathrm{O}^{k+3}`$) and `Win 59` (`EXP_W2:0` on `. -> #`, left, `S0:1`) returns to $`\mathcal{C}(w_0[:-3]\mathrm{O}^{k+3}, 0, 1, D')`$
     - If $`N > 1`$ and $`b_r \in \mathbb{N}`$: at the rightmost `C` of $`\mathrm{sep}(r)`$, its left neighbor is `C`, matching **`Win 6` (`CC -> CC`, left, `M:1`)**.
   - *Phase 1 (`M:1`, `M_O:1`, `F:0`, `B:1`, `SKIP_O:1`):* `Win 9` converts $`u_j`$ `C`s into `#`s, `Wins 10–11` heal `# -> O` entering `M_O:1`, `Wins 12–13` heal `O/# -> O` moving left, on `C`, either it is the internal `C` of `OCO` (left neighbor `O/#`, matching **`Wins 16–17`**, healing `# -> O` and staying in `M_O:1`) or it is the rightmost `C` of `CC` (right neighbor just healed to clean `O`, matching **`Win 15` (`CCO -> CC#`, right, `F:0`)**), at cell `-1` (`.`), cell `0` was just healed to clean `O`, matching **`Win 14` (`.O -> .#`, right, `F:0`)**. Thus the Clean Suffix & Telescoping Invariant $`\#_i = a_i - a_{\mathrm{tgt}} + 1`$ holds identically via `Wins 35–37` (`F:0`), `Wins 21–23` (`B:1`), `Win 18` (`SKIP_O:1` on `#`), `Win 19` (`SKIP_O:1` on `.` for Case 0, followed by `P:0` `Wins 45–47` hitting `.` at $`|w_0|-1`$), and **`Win 20` (`SKIP_O:1` on `CC -> CC`, left, `M:1`)** (valid because `#` is never placed on the second `O` of `OCO`, so `SKIP_O:1` only meets `CC` separators or `.`).
   - *Phase 2 (Case 1 / Case 2 Dispatch & Comparison):* When $`\#_q = 0`$, `F:0` sweeps right across clean `{O, C}` (`Wins 35–36`) to the leftmost `.` of remaining gap $`.^g`$ ($`g \ge 1`$) before `#^k` ($`k \ge 1`$):
     - If $`g \ge 2`$: matches **`Win 38` (`.. -> O.`, left, `L_CMP:1`)**. `L_CMP:1` (`Wins 26–27`) sweeps left to $`q`$'s rightmost `#`, whose right neighbors are clean word symbols (at least 2 symbols since $`q < r`$), exhaustively matching **`Win 28` (`#O -> ##`, `F:0`)**, **`Win 29` (`#CC -> #CC`, `FILL_O:0`)**, or **`Win 30` (`#CO -> #CO`, `GO_UNDO:0`)** On `Win 29`, `FILL_O:0` (`Wins 41–43`) turns `.^g -> O^g` so cell $`|w_0|-1`$ is clean `O` when hitting `#` at $`|w_0|`$, matching **`Win 44` (`O# -> ##`, left, `R:1`)**. On `Win 30`, `GO_UNDO:0` (`Wins 55–57`) and `UNDO_GAP:1` (`Wins 24–25`) restore $`.^{b_r+1}`$ and climb via `B:1 -> SKIP_O:1 -> Win 20 -> M:1`.
     - If $`g = 1`$ and $`b_r \ge 1`$ (reject): cell $`|w_0|-2`$ is filled `O`, matching **`Win 39` (`O.# -> ..#`, left, `UNDO_GAP:1`)**, which restores the gap, heals all $`b_r + 1`$ `#`s of $`q`$ via `Win 23` + `Win 18`, and climbs via `Win 20`.
     - If $`g = 1`$ and $`b_r = 0`$ (Case 1 accept): cell $`|w_0|-2`$ is `C` of $`\mathrm{sep}(r)`$, matching **`Win 40` (`C.# -> CCO`, left, `R:1`)**, entering Phase 3 with $`P[0] = \mathrm{O}`$ written at $`|w_0|`$
   - *Phase 3 (Copy Loop):* `R:1` (`Wins 31–34`), `G:0` (`Wins 53–54`), `P:0` (`Wins 45–48`), and `F_CP:0` (`Wins 49–52`) execute the identical strict $`+1`$-cell/shuttle periodic copier and exit via `Win 45` (`P:0` on `. -> #`, left, `S0:1`) at $`\mathcal{C}(w', 0, 1, D')`$ with $`D' \subseteq \{i < |w'| : w'[i] = \mathrm{O}\}`$.
   - **Induction Conclusion:** Every legal masked turn executes a finite sequence of the `59` core windows (strict loop progress, terminating in finite bit-steps), preserves 2-bit alignment, fires `(44, 0)` **`0` times**, visits `{52, 54, 56}` **`0` times**, and implements $`\Phi_{\mathrm{TRUE}}`$ verbatim.

3. **Algebraic All-$`K`$ Reflection ($`\forall K \ge 1`$) & Zero-Boot Blank-Tape Trajectory (`0^∞`):**
   From `S1:1` at cell `-1` on `... . . [.] #^K` (`#` at `1..K`, any $`K \ge 1`$), `Win 3` writes `#CCOC` at `-3..1` (executing `(44, 0)` once and visiting state `56` twice at offsets `+8, +10`) and exits to `P:0` at cell `2`:
   - **$`K = 1`$:** Cell `2` is `.`, so `Win 45` (`P:0` on `. -> #`, left, `S0:1`) enters `S0:1` on `#CCOC#` = `0(0) #^2` (with 1 valid dormant `#` at cell `-3`).
   - **$`K \ge 2`$:** Cell `2` is `#` (with `#^{K-2}` at `3..K`), so `Win 48` (`P:0` on `# -> O`, left, `R:1`) writes `O` at `2`, `R:1` (`Wins 31, 32, 34`) scans left to `#` at `-3`, restores `O`, and enters `G:0` at `-2` on exact `O [G:0@C] C O C O #^{K-2}` (period `CCOCO`, copy fuel $`K - 2`$). Writing $`K - 2 = 5m + r`$ ($`m = \lfloor (K - 2)/5 \rfloor`$, $`r \in \{0..4\}`$), Phase 3's copier runs with `0` extra beeps and `0` visits to `{52, 54, 56}`, launching $`U_m = 0(\omega^{m+1}) \#^3`$ ($`r \in \{0, 1, 2\}`$) or $`U_m(0) = 0(\omega^{m+1}(0)) \#^2`$ ($`r \in \{3, 4\}`$) with 1 valid dormant `#`
   - **Blank-Tape Boot (`0^∞`):** Literal simulation from `q = 0` (`A0 = 1RB`) visits `{52, 54, 56}` `0` times before BEEP #1, emits **BEEP #1 at 0-idx `t = 7`** (`1`-idx `8`, $`K_1 = 1`$, gap `4`) $`\to`$ state `56` at `15, 17` $`\to`$ launches $`0(0) \#^2`$ at `t = 26` (`27`) $`\to`$ executes Round 1 cleanly to **BEEP #2 at 0-idx `t = 203`** (`204`, **$`K_2 = 8`$**, gap `4`) $`\to`$ state `56` at `211, 213` $`\to`$ launches **$`U_1 = 0(\omega^2) \#^3`$ at `t = 444`** (`445`). From $`K_2 = 8 \ge 2`$ onward, every round $`b \ge 2`$ uses the generic $`K \ge 2`$ launch with $`K_{b+1} > K_b`$, emitting exactly `1` transition beep `(44, 0)` and `2` visits to state `56` per round forever in $`\mathbb{N}`$. $`\blacksquare`$

*(By `pi11_cabi_sound` in [BuchholzOrdinals/Engine.lean#L18](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/Engine.lean#L18), $`\Pi^1_1\text{-CA} + \mathrm{BI}`$ is sound for the standard model $`\mathbb{N}`$ and therefore **cannot prove the negation** of infinite beeping for any of the three champions)*

---

## 4. The `TextbookBuchholz` Dominance Theorem (Unprovability Direction)

We now prove with complete rigor that `Pi11CABI` ($`\Pi^1_1\text{-CA} + \mathrm{BI}`$) **cannot prove** that our `UBH_OMEGA_TRUE` champions beep infinitely often, by directly dominating `Mira-Cult`'s Lean-verified `TextbookBuchholz` final-age function $`R_{\mathrm{TB}}(\mathrm{cTower}(r), 1)`$ ([BuchholzOrdinals/HydraSpec.lean](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/HydraSpec.lean), [BuchholzOrdinals/Ordinal/Growth.lean](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/Ordinal/Growth.lean), [BuchholzOrdinals/Engine.lean](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/Engine.lean)).

Recall `TextbookBuchholz.license` (`captureFin v0 u = (v0 ≤ u)`, `bareKeepOne = false`):
- $`\mathrm{cTower}(r) := \mathrm{seed}(r + 1) = [D_0(D_\omega^{r+1}([]))] \in \mathrm{InT0}`$.
- `R a x` (`Defs.lean:66`) computes the final 1-based age by well-founded recursion on `T0Rel`:
  - `R [] x = x`,
  - `R a x = R (stepConstOT a) x` when `otDom a ∈ {.one, .fan2}`,
  - `R a x = R (stepOmegaOT (x - 1) a) (x + 1)` when `otDom a = .omega`.
- Let $`G_{\mathrm{TRUE}}(F, k)`$ denote the final output mark count $`K_{\mathrm{out}}`$ when $`\Phi_{\mathrm{TRUE}}`$ halts starting from $`(\mathrm{enc}(F), k)`$.

### Lemma 4.1 (Mass Monotonicity & Prefix Exposure)
1. On every legal turn $`(w, n) \to (w', n')`$, $`W(w', n') = W(w, n)`$ on Case 0 (root deletion) and $`W(w', n') \ge W(w, n) + 1`$ on Cases 1, 2, 3 (verified across all `1,840` $`N \le 4`$ turns in [verify_champions_readonly.py](verify_champions_readonly.py)).
2. Every turn preserves all nodes strictly left of the rightmost leaf and removes at most one old node. Since every run terminates (Lemma 3.1), for **any** nonempty preorder prefix $`F_0`$ of $`F`$, there is a first turn at which $`F_0`$ is **exposed** as the entire remaining forest, and its effective fuel at exposure satisfies:

   ```math
   k_{\mathrm{exp}} \;=\; W_{\mathrm{exp}} - |\mathrm{enc}(F_0)| \;\ge\; W(F, k) - |\mathrm{enc}(F_0)| \;=\; k + |\mathrm{enc}(F)| - |\mathrm{enc}(F_0)|.
   ```

### Lemma 4.2 (Equation (1) Exponential $`\omega`$-Blowup)
Suppose a forest $`F = F_0 \mathbin{++} [D_\omega([])]`$ has rightmost leaf $`D_\omega([])`$ at depth $`\ge 1`$, with prefix length $`a := |\mathrm{enc}(F_0)| + u + 2 = |\mathrm{enc}(F_0 \mathbin{++} [D_\omega([])])| - 3`$ (before the `OCO` of $`D_\omega`$) and effective fuel $`k \ge 256`$ satisfying $`a \le (k + 2)/8`$.
1. Case 3 replaces $`D_\omega([])`$ by $`D_d([])`$ where $`d := k + 2`$, at effective fuel $`k_d = 1 < d`$.
2. For each $`j = d, d - 1, \dots, 1`$, when $`F_0 \mathbin{++} [D_j([])]`$ is first exposed at fuel $`k_j`$, its Case 2 period $`P`$ has length $`|P| \le a + j`$ and emits at least $`\lfloor (k_j + 1) / (a + j) \rfloor`$ extra complete periods, each ending in a distinct marked non-root vertex of label $`j - 1`$ that requires at least $`j`$ distinct non-root cuts (each gaining $`\ge 1`$ in mass $`W`$) before disappearing. Together with $`+1`$ from the initial cut and $`+1`$ from shortening the exposed leaf encoding by one `O`:

   ```math
   k_{j - 1} \;\ge\; k_j + 2 + j \left\lfloor \frac{k_j + 1}{a + j} \right\rfloor. \tag{1}
   ```

3. Starting from $`k_d = 1 < d = k + 2`$, the linear term $`+2`$ in (1) gives $`k_j \ge 1 + 2(d - j)`$ for all $`0 \le j \le d`$. In particular, for every $`j \le \lfloor d/2 \rfloor`$ we have $`2(d - j) \ge d`$, so $`k_j \ge 1 + d > d`$. Across the amplification interval $`\lceil d/4 \rceil \le j \le \lfloor d/2 \rfloor`$, we have $`k_j \ge d`$, $`a \le d/8 \le j`$, and $`k_j + 1 \ge a + j`$, so $`\lfloor (k_j + 1)/(a + j) \rfloor \ge \frac{k_j + 1}{2(a + j)} \ge \frac{k_j}{4j}`$, yielding $`k_{j-1} \ge \frac{5}{4} k_j`$. Since $`(5/4)^4 > 2`$ and $`\lfloor d/2 \rfloor - \lceil d/4 \rceil \ge (d - 5)/4`$, for all $`d \ge 256`$:
   - **At every exposed target label $`j^* \in [0, \lceil d/4 \rceil]`$** (including $`j^* = x - 1`$ when $`x - 1 \le d/4`$ AND $`j^* = 0`$), the effective fuel at first exposure of $`F_0 \mathbin{++} [D_{j^*}([])]`$ satisfies:

     ```math
     k_{\text{at } j^*} \;\ge\; k_{\lceil d/4 \rceil} \;\ge\; d \cdot \left(\frac{5}{4}\right)^{(d-5)/4} \;>\; 2^{d / 16} \;>\; 2^{d / 32} \;=\; 2^{(k + 2) / 32}.
     ```

   - Furthermore, when $`j^* = 0`$ is subsequently cut (Case 1), $`F_0`$ is preserved verbatim to the left and mass is nondecreasing, so at first exposure of $`F_0`$ itself, $`k_{\text{at } F_0} \ge 2^{(k + 2) / 32}`$.

*(Note: If the rightmost subtree of $`F = F_0 \mathbin{++} [S]`$ is any pure $`\omega`$-chain $`S = \omega^d`$ ($`d \ge 1`$) at depth $`\ge 1`$ and $`k \ge 256`$ with $`|\mathrm{enc}(F_0 \mathbin{++} [D_\omega([])])| - 3 \le (k + 2)/8`$, then the root $`\omega`$ of $`S`$ must be exposed as a bare leaf $`F_0 \mathbin{++} [D_\omega([])]`$ with fuel $`\ge k`$ before $`F_0`$ is exposed, so burning $`S`$ completely exposes $`F_0`$ with fuel $`\ge 2^{(k+2)/32}`$.)*

### Theorem 4.3 ($`\Omega`$-Padding Simulation Theorem)
Define a pure $`\omega`$-chain inductively as $`\omega^1 := D_\omega([])`$ and $`\omega^{d+1} := D_\omega([\omega^d])`$. For $`a \in \mathrm{InT0}`$ and a legal `UBH_OMEGA_TRUE` forest $`F`$, write **$`a \sqsubseteq_\Omega F`$** ("$`F`$ $`\Omega`$-dominates $`a`$") if $`F`$ is obtained from $`a`$ by inserting zero or more pure $`\omega`$-chains $`\omega^d`$ ($`d \ge 1`$) as child siblings (never at depth $`0`$, and never as ancestors of nodes of $`a`$) such that:
- **Padding Condition:** Every node $`v`$ of $`a`$ that has $`\ge 1`$ child in $`a`$ has **at least one** inserted pure $`\omega`$-chain strictly to the **left** of all of $`v`$'s children from $`a`$.

**Theorem 4.3:** For every $`a \in \mathrm{InT0}`$, every $`x \ge 1`$, every legal forest $`F`$ with $`a \sqsubseteq_\Omega F`$, and every effective fuel $`k`$ satisfying

```math
k \;\ge\; \max\!\big(2048,\; 32 (x + 2)(m + 4)\big) \qquad \big(m := |\mathrm{enc}(F)|\big),
```

we have:

```math
G_{\mathrm{TRUE}}(F, k) \;\ge\; R_{\mathrm{TB}}(a, x).
```

**Proof.** By well-founded induction on $`a`$ under `T0Rel` (`acc_T0Rel` in `Defs.lean`), with an inner induction on the number of extra pure $`\omega`$-chains sitting strictly to the right of $`a`$'s rightmost leaf in $`F`$.

- **Inner Step (Burning Rightmost Extra $`\omega`$-Chains):** If the rightmost leaf of $`F`$ belongs to an inserted pure $`\omega`$-chain $`S = \omega^d`$ strictly right of $`a`$'s rightmost leaf, let $`F = F_0 \mathbin{++} [S]`$. Then $`a \sqsubseteq_\Omega F_0`$, $`F_0 \mathbin{++} [D_\omega([])]`$ is a prefix of $`F`$, and $`|\mathrm{enc}(F_0 \mathbin{++} [D_\omega([])])| - 3 < m \le k / 96 < (k + 2)/8`$. By Lemma 4.2, burning $`S`$ exposes $`F_0`$ with fuel $`k' \ge 2^{(k+2)/32} > k \ge \max(2048, 32(x+2)(|\mathrm{enc}(F_0)|+4))`$, and we conclude by the inner IH.

Now assume the rightmost leaf of $`F`$ is the exact rightmost leaf $`r`$ of $`a`$ (since inserted $`\omega`$-chains are siblings only, every node of $`a`$ has the exact same ancestor labels in $`F`$ as in $`a`$). Check all cases of `otDom a`:

1. **Single-Root Base Case ($`a = [D_0([])]`$):** `UBH_OMEGA_TRUE` encodes nonempty forests, so the base case of the `InT0` recursion is $`a = [D_0([])]`$ (`stepConstOT a = []`, $`R_{\mathrm{TB}}([D_0([])], x) = R_{\mathrm{TB}}([], x) = x`$). After burning any extra $`\omega`$-chains right of the root via the inner IH, $`F = [(0, 0)]`$ (`O`) and Case 0 halts immediately with $`G_{\mathrm{TRUE}}([(0, 0)], k) = k \ge 32(x + 2) \cdot 5 > x = R_{\mathrm{TB}}([D_0([])], x)`$.
2. **`otDom a = .one` with Multiple Roots ($`a = a_0 \mathbin{++} [D_0([])]`$, $`a_0 \ne []`$):** Case 0 deletes the rightmost root $`D_0([])`$, exposing $`F' = F \setminus \{D_0([])\}`$ with $`a_0 \sqsubseteq_\Omega F'`$, $`m' = |\mathrm{enc}(F')| < m`$, and $`k' = k + (m - m') > k \ge \max(2048, 32(x+2)(m'+4))`$. By outer IH on `stepConstOT a = a_0`, $`G_{\mathrm{TRUE}}(F, k) = G_{\mathrm{TRUE}}(F', k') \ge R_{\mathrm{TB}}(a_0, x) = R_{\mathrm{TB}}(a, x)`$.
3. **`otDom a = .fan2`, Subcase 3A (Case 1: parent $`p = D_v(b \mathbin{++} [D_0([])])`$ in $`a`$):**
   Since $`p`$ is non-leaf in $`a`$, by the Padding Condition $`p_F = D_v(S, b_F, D_0([]))`$ where $`S = \omega^d`$ ($`d \ge 1`$) is its leftmost extra child. Let $`Q := D_v(S, b_F)`$, so $`|Q| \le m`$. Since $`k \ge 32(x+2)(m+4) \ge 96m`$, Case 1 emits at least $`3`$ full copies $`[Q_1, Q_2, Q_3]`$ in place of $`p_F`$:
   - Define the prefix $`F' := F[p_F \mapsto Q_1, Q_2]`$ (length $`m' \le 2m`$) and note $`a' = \mathrm{stepConstOT}(a) \sqsubseteq_\Omega F'`$ (if $`b = []`$, $`Q_1 = Q_2 = D_v(S)`$ still satisfies $`D_v([]) \sqsubseteq_\Omega D_v(S)`$).
   - Define the longer prefix $`F_3 := F' \mathbin{++} [D_v(S)]`$ (the start of $`Q_3`$, length $`m_3 \le 3m`$).
   - By Lemma 4.1, $`F_3`$ is exposed before $`F'`$ with fuel $`k_3 \ge m + k - m_3 \ge k - 2m \ge \max\!\big(2012,\; 30(x+2)(m+4)\big) > 256`$ (since $`k \ge 2048`$ and $`m \le k/96 - 4`$ give $`k - 2m > 2013 > 2012`$). Since $`S = \omega^d`$ begins as the first child of $`D_v`$ (separator `CC`, length $`2`$) and $`|\mathrm{enc}(S)| \ge 5`$, the prefix length before the `OCO` of $`S`$'s root $`\omega`$ satisfies:

     ```math
     |\mathrm{enc}(F' \mathbin{++} [D_v([])])| + 2 \;=\; |\mathrm{enc}(F' \mathbin{++} [D_v(D_\omega([]))])| - 3 \;\le\; m_3 - 3 \;<\; 3m \;\le\; \frac{k_3 + 2}{8}
     ```

     (because $`k_3 \ge 90m + 360 \implies (k_3 + 2)/8 > 11.25 m > 3m`$).
   - By Lemma 4.2, burning $`S = \omega^d`$ inside $`Q_3`$ exposes $`F' \mathbin{++} [D_v([])]`$ with fuel $`\ge 2^{(k_3+2)/32}`$. Subsequent elimination of $`D_v([])`$ preserves $`F'`$ and satisfies **mass nondecrease** ($`W_{\text{at } F'} \ge W_{\text{at } F' \mathbin{++} [D_v([])]}`$ by Lemma 4.1), exposing $`F'`$ with fuel:

     ```math
     k' \;\ge\; 2^{(k_3 + 2)/32} \;\ge\; 2^{(k - 2m)/32} \;\gg\; 2k \;\ge\; \max\!\big(2048,\; 32(x+2)(2m + 4)\big)
     ```

     (since $`(k - 2m)/32 \ge 62`$, and $`2^u > 66u`$ for all $`u \ge 62`$).
   - By outer IH on $`(a', x)`$, $`G_{\mathrm{TRUE}}(F, k) = G_{\mathrm{TRUE}}(F', k') \ge R_{\mathrm{TB}}(a', x) = R_{\mathrm{TB}}(a, x)`$.
4. **`otDom a = .fan2`, Subcase 3B (Case 2: leaf $`r = D_{u+1}([])`$ captured by nearest ancestor $`q = D_{v_0}(B)`$ with $`v_0 \le u`$):**
   Because $`q`$ is non-leaf in $`a`$, $`q_F`$ begins with an extra pure $`\omega`$-chain $`S = \omega^d`$ ($`d \ge 1`$) strictly left of $`q`$'s $`a`$-children. Thus the Case 2 period $`P`$ (strictly between $`q_F`$ and $`r`$, with $`r`$ lowered to $`D_u([])`$) has length $`|P| \le m`$ and begins with $`S = \omega^d`$. Since $`k \ge 96m`$, Case 2 emits $`\ge 2`$ full periods (giving `D_u(b0_F, D_u(S, ...))` inside $`q_F`$):
   - Let $`F'`$ be the prefix ending right after the first copy of $`b0_F`$ inside $`D_u`$ ($`m' \le 2m`$), then $`a' = \mathrm{stepConstOT}(a) \sqsubseteq_\Omega F'`$ (even in the bare case $`b_0 = []`$, $`D_u([]) \sqsubseteq_\Omega D_u(S)`$).
   - Immediately after $`F'`$ sits the second period $`D_u(S, \dots)`$, giving prefix $`F_3 := F' \mathbin{++} [D_u(S)]`$ of length $`m_3 \le 3m`$, with $`|\mathrm{enc}(F' \mathbin{++} [D_u([])])| + 2 \le m_3 - 3 < 3m \le (k_3 + 2)/8`$.
   - Identically to Subcase 3A, Lemma 4.1 (mass nondecrease) + Lemma 4.2 burn $`S`$ and expose $`F'`$ with fuel $`k' \ge 2^{(k - 2m)/32} \ge \max(2048, 32(x+2)(m'+4))`$.
   - By outer IH on $`(a', x)`$, $`G_{\mathrm{TRUE}}(F, k) = G_{\mathrm{TRUE}}(F', k') \ge R_{\mathrm{TB}}(a', x) = R_{\mathrm{TB}}(a, x)`$.
   *(Subcases 3A and 3B hold across all `357` $`N \le 4`$ `TextbookBuchholz` Case 0/1/2 trees with 0 exceptions.)*
5. **`otDom a = .omega` (Case 3: leaf $`r = D_\omega([])`$):**
   Here $`a' = \mathrm{stepOmegaOT}(x - 1)(a)`$ and $`x' = x + 1`$. Since $`k \ge 32(x + 2)(m + 4)`$, we have $`d := k + 2 \ge 2050`$, prefix length $`a_{\text{len}} \le m \le d/96 \le d/8`$, and target label $`j^* := x - 1 < k / 128 < d / 4`$.
   - By Lemma 4.2, evaluating $`D_\omega([])`$ to $`D_d([])`$ and waiting for the first exposure of $`j^* = x - 1`$ yields the exact forest $`F' := \mathrm{stepOmegaOT}(x - 1)(F)`$ (satisfying $`a' \sqsubseteq_\Omega F'`$ and $`m' = |\mathrm{enc}(F')| \le m + x`$) with fuel $`k' \ge 2^{(k + 2)/32}`$.
   - Check the invariant at $`(a', x + 1, F', k')`$:

     ```math
     32(x + 3)(m' + 4) \;\le\; 32(x + 3)(m + x + 4) \;\le\; 32(x + 3)(m + 4) + 32(x + 3)^2 \;<\; k^2 \;<\; 2^{k/32} \;\le\; k'
     ```

     (since $`k \ge 32(x+2)(m+4) \ge 128(x+2)`$ gives $`32(x+3)(m+4) \le 2k`$ and $`32(x+3)^2 < k^2/2`$, while $`2^{k/32} > k^2`$ for all $`k \ge 2048`$).
   - By outer IH on $`(a', x + 1)`$, $`G_{\mathrm{TRUE}}(F, k) = G_{\mathrm{TRUE}}(F', k') \ge R_{\mathrm{TB}}(a', x + 1) = R_{\mathrm{TB}}(a, x)`$. $`\blacksquare`$

### Lemma 4.4 (Splitting Lemma & Seed Calibration: $`U_{100(r+10)} \to F^{**}_r`$)
For every $`r \ge 0`$ and every $`k_0 \ge 1`$, define $`m_r := 100(r + 10)`$ and the launch seed $`U_{m_r} = 0(\omega^{m_r + 1})`$. Then:

```math
G_{\mathrm{TRUE}}\big(U_{m_r},\; k_0\big) \;\ge\; R_{\mathrm{TB}}\big(\mathrm{cTower}(r),\; 1\big).
```

**Proof.**
1. **Mass Conversion to $`0(\omega^{2r+3})`$:** Since $`m_r + 1 = 100r + 1001 \ge 2r + 3`$, $`0(\omega^{2r+3})`$ (encoding length $`5(2r+3) + 1 = 10r + 16`$) is a strict prefix of $`U_{m_r}`$ (initial mass $`W_0 = 5(m_r + 1) + 1 + k_0 \ge 500(r + 10) + 7`$). At first exposure of $`0(\omega^{2r+3})`$, Lemma 4.1 gives effective fuel $`k_{\mathrm{exp}} \ge 490r + 4991 \ge 4991`$, and the prefix length before the bottom `OCO` is $`a = 10r + 13 \le (k_{\mathrm{exp}} + 2)/8`$.
2. **Initial Exponential Recharge ($`0(\omega^{2r+3}) \to 0(\omega^{2r+2})`$):** Applying Lemma 4.2 to the bottom $`\omega`$ of $`0(\omega^{2r+3})`$ exposes $`E_{r, 0} := 0(\omega^{2r+2})`$ with effective fuel:

   ```math
   k_0^* \;\ge\; 2^{(490r + 4993)/32} \;\ge\; 2^{15r + 156}.
   ```

3. **Top-Down Splitting Claim (Entry-Length Bound Only, No Intermediate-Length Hypothesis):**
   We claim that for every $`d \ge 1`$, every legal prefix context $`C[\cdot]`$ (with hole at depth $`\ge 1`$ as the rightmost subtree) of **entry length** $`L := |\mathrm{enc}(C[\omega^{d+1}])|`$, and every fuel $`k \ge \max(2048, 256 L)`$, `UBH_OMEGA_TRUE` starting from $`(C[\omega^{d+1}], k)`$ exposes $`C[\omega^d, \omega^d]`$ with fuel

   ```math
   k_{\mathrm{out}} \;\ge\; 2^{63 k / 2048} \;>\; 2^{k / 33} \qquad \left(\text{since } \frac{63}{2048} - \frac{1}{33} = \frac{31}{67584} > 0\right).
   ```

   *Proof of claim by induction on $`d \ge 1`$:*
   - *Base $`d = 1`$ ($`C[\omega^2] = C[\omega(\omega)]`$):* Prefix before the bottom `OCO` is $`a = L - 3 < L \le k/256 < (k + 2)/8`$, so Lemma 4.2 ($`j^* = 0`$) exposes $`C[\omega(0)]`$ with fuel $`k_1 \ge 2^{(k+2)/32}`$ (note Lemma 4.2 handles Case 3's large transient word of length $`L + k`$ directly). Case 1 on leaf `0` duplicates its parent $`\omega`$ (period `OCOCCC`, length $`6 < L \ll k_1`$) into far more than $`3`$ copies, exposing $`F_3 = C[\omega, \omega, \omega]`$ (exact length $`L + 7 < 2L`$) with fuel $`k_3 \ge k_1 - |\mathrm{enc}(F_3)| > 2^{(k+2)/32} - 2L > k`$. Burning the 3rd copy $`\omega`$ via Lemma 4.2 (prefix $`< 2L \le k/128 < (k_3 + 2)/8`$) exposes $`C[\omega, \omega]`$ with fuel $`k_{\mathrm{out}} \ge 2^{(k_3 + 2)/32} > 2^{k/32} > 2^{63k/2048} > 2^{k/33}`$.
   - *Inductive step $`d \ge 2`$:* Write $`C[\omega^{d+1}] = C'[\omega^d]`$ where $`C'[\cdot] = C[\omega(\cdot)]`$ has the **exact same entry length** $`L`$. By IH for $`d - 1`$, the run exposes $`F_1 := C[\omega(\omega^{d-1}, \omega^{d-1})]`$ with fuel $`k_1 \ge 2^{63k/2048}`$. By Lemma 4.1, its prefix $`F_2 := C[\omega(\omega^{d-1}, \omega)]`$ (equal to $`F_1`$ if $`d = 2`$, exact length $`|\mathrm{enc}(F_2)| = L + d - 1 < 2L`$ since $`L > 5(d+1)`$) is exposed with fuel $`k_2 \ge k_1 \ge 2^{63k/2048} \gg 256(2L)`$. Applying Lemma 4.2 ($`j^* = 0`$) to the rightmost $`\omega`$ of $`F_2`$ exposes $`C[\omega(\omega^{d-1}, 0)]`$ with fuel $`k_3 \ge 2^{(k_2 + 2)/32}`$. Case 1 on leaf `0` duplicates its parent $`\omega^d`$ (period length $`6d < 2L \ll k_3`$) into far more than $`3`$ copies, exposing $`F_3 := C[\omega^d, \omega^d, \omega^d]`$ (exact length $`L - 5 + 12d < 4L \le k/64`$) with fuel $`k_4 \ge k_3 - 4L > k_2`$. Burning the 3rd copy $`\omega^d`$ via Lemma 4.2 (prefix before its root $`\omega`$ is $`< 4L \ll (k_4 + 2)/8`$) exposes $`C[\omega^d, \omega^d]`$ with fuel $`k_{\mathrm{out}} \ge 2^{(k_4 + 2)/32} > 2^{k_2/32} \gg 2^{63k/2048} > 2^{k/33}`$.

4. **Exact Split-Entry Length Bound ($`E_{r, 0} \to E_{r, 1} \to \cdots \to E_{r, r} \to F^{**}_r`$):**
   Each top-down split consumes 2 units of chain height: splitting $`\omega^{2s+2} \to (\omega^{2s+1}, \omega^{2s+1}) = (\omega^{2s+1}, \omega(\omega^{2s}))`$ leaves $`\omega^{2s+1}`$ as left padding and enters the root $`\omega`$ of the right sibling before splitting $`\omega^{2s}`$ at the next level. Parameterize the $`r + 1`$ split stages by $`j = 0, 1, \dots, r`$ with $`s := r - j \in \{r, r-1, \dots, 0\}`$, defining the **split-entry forest**

   ```math
   E_{r, j} \;=\; 0\Big(\omega^{2r+1},\; \omega\big(\omega^{2r-1},\; \dots,\; \omega(\omega^{2s+3},\; \omega^{2s+2})\dots\big)\Big)
   ```

   (so $`E_{r, 0} = 0(\omega^{2r+2})`$), and final target forest $`E_{r, r+1} := F^{**}_r = 0\big(\omega^{2r+1},\, \omega(\omega^{2r-1},\, \dots,\, \omega(\omega, \omega)\dots)\big)`$.
   - Compute the **exact split-entry length** $`L_{\mathrm{entry}}(r, j) := |\mathrm{enc}(E_{r, j})|`$: root `(0, 0)` has length `1`, each already-split outer level $`t \in \{s + 1, \dots, r\}`$ contributes its left padding chain $`\omega^{2t+1}`$ ($`5(2t+1)`$ chars) plus the right sibling root $`\omega`$ returning across depth drop $`u = 2t + 1`$ (`C^{2t+3} OCO`, length $`2t + 6`$), totaling $`12t + 11`$ chars, and the remaining unsplit inner chain $`\omega^{2s+2}`$ consists of $`2s + 2`$ descending `CCOCO` steps ($`5(2s + 2)`$ chars). Therefore, for every $`j \in \{0, \dots, r\}`$ ($`s = r - j`$):

     ```math
     L_{\mathrm{entry}}(r, j) \;=\; 1 + \sum_{t = s + 1}^{r} (12t + 11) + 5(2s + 2).
     ```

   - Advancing to the next split boundary increases entry length by **exactly $`12s + 1 > 0`$** (for $`j < r`$: $`(12s + 11) + 5(2s) - 5(2s + 2) = 12s + 1`$, and at the final split $`j = r`$, $`s = 0`$: $`|\mathrm{enc}(F^{**}_r)| - L_{\mathrm{entry}}(r, r) = 11 - 10 = 1 = 12 \cdot 0 + 1`$). Hence EVERY split-entry word satisfies:

     ```math
     L_{\mathrm{entry}}(r, 0) \;<\; L_{\mathrm{entry}}(r, 1) \;<\; \cdots \;<\; L_{\mathrm{entry}}(r, r) \;<\; |\mathrm{enc}(F^{**}_r)| \;=\; 1 + \sum_{t = 0}^{r} (12t + 11) \;=\; 6(r + 1)^2 + 5(r + 1) + 1.
     ```

   - Because only **split-entry** lengths enter the Splitting Claim's hypothesis $`k_j^* \ge \max(2048, 256 L_{\mathrm{entry}}(r, j))`$ (transient Case 3 words inside a split are handled internally by Lemma 4.2, and exposed endpoints strictly regain fuel), an immediate induction on $`j = 0, 1, \dots, r`$ shows:

     ```math
     256 L_{\mathrm{entry}}(r, j) \;<\; 256 |\mathrm{enc}(F^{**}_r)| \;=\; 256\big(6(r+1)^2 + 5(r+1) + 1\big) \;\ll\; 2^{15r + 156} \;\le\; k_0^* \;\le\; k_j^*,
     ```

     and each split $`E_{r, j} \to E_{r, j+1}`$ yields $`k_{j+1}^* \ge 2^{63 k_j^* / 2048} > 2^{k_j^* / 33} > k_j^*`$.
   - At $`j = r + 1`$, $`F^{**}_r`$ is exposed with fuel $`k^* := k_{r+1}^* \ge 2^{15r + 156} \ge \max\!\big(2048,\; 32 \cdot 3 \cdot (|\mathrm{enc}(F^{**}_r)| + 4)\big)`$. Moreover, $`\mathrm{cTower}(r) = 0(\omega^{r+1}) \sqsubseteq_\Omega F^{**}_r`$ holds literally: the rightmost spine of $`F^{**}_r`$ is $`0(\omega^{r+1})`$, and every non-leaf node at depth $`j \in \{0, \dots, r\}`$ has the inserted pure $`\omega`$-chain $`\omega^{2(r-j)+1}`$ strictly to the left of its right-spine child.
5. **Conclusion:** By determinism of $`\Phi_{\mathrm{TRUE}}`$ and Theorem 4.3 applied to $`(a, x) = (\mathrm{cTower}(r), 1)`$ and $`(F, k) = (F^{**}_r, k^*)`$, $`G_{\mathrm{TRUE}}(U_{m_r}, k_0) = G_{\mathrm{TRUE}}(F^{**}_r, k^*) \ge R_{\mathrm{TB}}(\mathrm{cTower}(r), 1)`$. $`\blacksquare`$

---

### Theorem 4.5 (Two-Sided Independence from Full `Pi11CABI` = $`\Pi^1_1\text{-CA} + \mathrm{BI}`$)
Let $`M`$ be any of our three champions (`ms_pi11cabi_true_22x5_75arm`, `ms_pi11cabi_true_22x4_80arm`, or `bin_pi11cabi_true_Q58`) with its target event predicate $`\mathrm{Ev}_M(q, s)`$:
- **Transition-Beeper (`58×2` `(44, 0)`, `22×5` `(18, 0)`, `22×4` `(18, 0)`):** $`\mathrm{Ev}_M(q, s) :\equiv (q = q_{\mathrm{beep}} \land s = s_{\mathrm{beep}})`$,
- **State-Beeper (`58×2` state `56` ONLY):** $`\mathrm{Ev}_{M_{58}}^{\mathrm{st}}(q, s) :\equiv (q = 56)`$.

Then the $`\Pi^0_2`$ counting sentence $`\varphi_M^{\mathrm{cnt}}`$ (asserting $`M`$ performs arbitrarily many $`\mathrm{Ev}_M`$-events on $`0^\infty`$), the arbitrarily-late-event sentence $`\varphi_M^{\mathrm{inf}} :\equiv \forall N\, \exists t \ge N,\, \mathrm{Ev}_M(\mathrm{state}_M(t), \mathrm{sym}_M(t))`$, and $`\neg \exists N\, \forall t \ge N\, \neg \mathrm{Ev}_M(\mathrm{state}_M(t), \mathrm{sym}_M(t))`$ are all **true in $`\mathbb{N}`$** and **independent of `Pi11CABI` ($`\Pi^1_1\text{-CA} + \mathrm{BI}`$)**.

**Proof.**
1. **Truth & Unprovability of the Negation:** Established by Lemmas 3.1, 3.2, 3.2(b) together with `pi11_cabi_sound` ([BuchholzOrdinals/Engine.lean#L18](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/Engine.lean#L18)).

2. **Explicit `IsBoundedBody 1 Q_M^{\mathrm{cnt}}` Construction in PA & Counting-Sentence Equivalence:**
   Matching [BuchholzOrdinals/Engine.lean#L35-L45](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/Engine.lean#L35-L45) and [buchholz-hydra-beeper/extensions/PROOF.md#L86](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/turing-machines/buchholz-hydra-beeper/extensions/PROOF.md#L86), define the $`\Pi^0_2`$ counting sentence

   ```math
   \varphi_M^{\mathrm{cnt}} \;\equiv\; \forall n\, \exists w.\; Q_M^{\mathrm{cnt}}(n, w),
   ```

   where $`Q_M^{\mathrm{cnt}}(n, w)`$ asserts that there exist step horizon $`t`$ with $`2t \le w`$ (so $`t < w`$ for $`t \ge 1`$, and every cell index $`p \le 2t`$ satisfies $`p \le w`$) and Gödel $`\beta`$-function array parameters $`c_q, d_q, c_h, d_h, c_T, d_T, c_e, d_e \le w`$ encoding:
   - states $`q_i = \beta(c_q, d_q, i) < Q`$ ($`0 \le i \le t`$),
   - shifted head positions $`h_i = \beta(c_h, d_h, i) \le 2t`$ representing signed coordinates $`h_i - t \in [-t, t]`$ ($`0 \le i \le t`$),
   - flattened tape entries $`T_{i, p} = \beta(c_T, d_T, i(2t+1) + p) < \Sigma`$ ($`0 \le i \le t`$, $`0 \le p \le 2t`$, cell $`p - t \in [-t, t]`$),
   - running event-count tally $`e_i = \beta(c_e, d_e, i) \le i`$ ($`0 \le i \le t`$),

   such that (expressing every $`\beta(c, d, k) = y`$ via the bounded quotient $`\exists q \le w.\, (c = q(1 + (k+1)d) + y \land y < 1 + (k+1)d)`$ since $`q \le c \le w`$, and guarding all step and tape-cell quantifiers by $`\forall i \le w\, (i \le t \to \dots)`$ and $`\forall p \le w\, (p \le 2t \to \dots)`$):
   - at $`i = 0`$: $`q_0 = q_{\mathrm{start}}`$, $`h_0 = t`$, $`e_0 = 0`$, and $`\forall p \le 2t.\, T_{0, p} = 0`$ (blank tape $`0^\infty`$),
   - for every $`0 \le i < t`$: the finite disjunction of $`M`$'s literal transitions maps $`(q_i, T_{i, h_i}) \mapsto (s', \delta, q')`$ with $`q_{i+1} = q'`$, $`h_{i+1} = h_i + 1`$ (if $`\delta = +1`$) or $`h_{i+1} + 1 = h_i`$ (if $`\delta = -1`$), $`T_{i+1, h_i} = s'`$, $`\forall p \le 2t.\, (p \ne h_i \to T_{i+1, p} = T_{i, p})`$, and $`e_{i+1} = e_i + \mathbf{1}_{\mathrm{Ev}_M(q_i, T_{i, h_i})}`$,
   - at $`i = t`$: $`e_t > n`$ (so at least $`n + 1`$ events occur at 0-indexed steps $`< t < w`$).

   Because every quantifier in $`Q_M^{\mathrm{cnt}}(n, w)`$ is explicitly bounded by $`w`$, **`IsBoundedBody 1 Q_M^{\mathrm{cnt}}` holds verbatim** for binary transition `(44, 0)`, binary state `56`, and 4/5-symbol native transition `(18, 0)` (no hydra concepts appear in $`Q_M^{\mathrm{cnt}}`$). Moreover, $`\mathrm{PA} \subset \mathrm{Pi11CABI}`$ (`pa_embeds_in_pi11_cabi`) proves $`\varphi_M^{\mathrm{cnt}} \leftrightarrow \varphi_M^{\mathrm{inf}} \leftrightarrow \neg \exists N\, \forall t \ge N\, \neg \mathrm{Ev}_M(t)`$ by finite counting ($`\mathrm{cnt}_M(N) \le N`$, so $`\mathrm{cnt}_M(t) > N`$ forces an event in $`[N, t)`$, conversely, $`\Sigma_1`$-induction on $`n`$ builds $`t`$ with $`\mathrm{cnt}_M(t) > n`$ from $`\varphi_M^{\mathrm{inf}}`$). Hence it suffices to refute `Pi11CABI` $`\vdash \varphi_M^{\mathrm{cnt}}`$, **bypassing any polynomial timing or shuttle-count bound completely**.

3. **Strict Round Growth & Generic Launch Threshold (Starting Binary at $`K_2 = 8`$):**
   Let $`t_b`$ and $`K_b`$ ($`b = 1, 2, \dots`$) denote the 0-indexed step count and clean mark count at the $`b`$-th transition beep of $`M`$ on $`0^\infty`$. Set the reflector offset $`c_0`$ and generic launch index $`b_{\min}`$:
   - `ms_pi11cabi_true_22x5_75arm`: $`c_0 = -1`$, $`b_{\min} = 1`$ ($`K_1 = 9`$, launching $`U_2 \#^3`$),
   - `ms_pi11cabi_true_22x4_80arm`: $`c_0 = 1`$, $`b_{\min} = 1`$ ($`K_1 = 1`$, launching $`U_0 \#^3`$),
   - `bin_pi11cabi_true_Q58`: $`c_0 = 2`$, **$`b_{\min} = 2`$** (after the exceptional Round 1 from $`K_1 = 1`$ launching $`0(0) \#^2`$, reaching BEEP #2 at **$`K_2 = 8 \ge 2`$**, where the generic $`K \ge 2`$ launch $`U_{\lfloor (K-2)/5 \rfloor}`$ begins).

   For every $`b \ge b_{\min}`$, Reflector #$`b`$ launches Round $`b`$ on $`W_{\mathrm{launch}}^{(b)} \in \{U_{m_b}, U_{m_b}(0)\}`$ with $`m_b = \lfloor (K_b - c_0)/5 \rfloor`$ and effective fuel $`f_b \in \{2, 3\}`$. Its initial mass is $`W_{\mathrm{init}}^{(b)} \ge 5 m_b + 9 \ge K_b - c_0 + 5 \ge K_b + 3`$, and Round $`b`$ contains at least one non-root $`\omega`$-node (hence executes at least one strictly mass-increasing turn before halting), so by Lemma 4.1 $`K_{b+1} = W_{\mathrm{final}}^{(b)} - 1 \ge W_{\mathrm{init}}^{(b)} \ge K_b + 3 > K_b`$. Together with $`K_1 = 1 < 8 = K_2`$ on `58×2`, we have $`K_{b+1} > K_b`$ for **every** $`b \ge 1`$, hence $`b \le K_b`$ for all $`b \ge 1`$ and $`K_b \to \infty`$.

4. **Contradiction via `pi11_cabi_pi02_bounded` at the Actual Exposed Fuel:**
   Suppose for contradiction that `Pi11CABI` $`\vdash \varphi_M^{\mathrm{cnt}}`$. Applying `pi11_cabi_pi02_bounded` ([BuchholzOrdinals/Engine.lean#L38-L45](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/Engine.lean#L38-L45)) at `TextbookBuchholz.license` and `IsBoundedBody 1 Q_M^{\mathrm{cnt}}` gives fixed $`r, K \in \mathbb{N}`$ such that for every $`n \in \mathbb{N}`$, there exists $`w \in \mathbb{N}`$ with $`Q_M^{\mathrm{cnt}}(n, w)`$ true in $`\mathbb{N}`$ and

   ```math
   2w + 2 \;<\; R_{\mathrm{TB}}\big(\mathrm{cTower}(r),\; \max(K,\, 2n + 2)\big).
   ```

   Since $`Q_M^{\mathrm{cnt}}(n, w)`$ certifies that at least $`n + 1`$ events occur at steps $`< t < w`$, the 0-indexed step $`s_{n+1}`$ of the $`(n + 1)`$-st event satisfies $`s_{n+1} < w`$, hence:

   ```math
   2 s_{n+1} + 2 \;<\; R_{\mathrm{TB}}\big(\mathrm{cTower}(r),\; \max(K,\, 2n + 2)\big).
   ```

   Because $`K_b \to \infty`$, choose a round index $`b_0 \ge b_{\min}`$ large enough that $`i := \lfloor K_{b_0} / 1000 \rfloor`$ satisfies:

   ```math
   i \;\ge\; r + 2, \qquad 1 + 2^i \;\ge\; \max(K,\; 4 K_{b_0} + 2), \qquad m_{b_0} = \lfloor (K_{b_0} - c_0)/5 \rfloor \;\ge\; 100(i + 12) = m_{i + 2}.
   ```

   Choose the counting input $`n`$:
   - **Transition-Beeper (`58×2`, `22×5`, `22×4`):** Set **$`n := b_0`$**. Since every round emits exactly `1` transition beep at its reflector and `0` in the core, the $`(b_0 + 1)`$-st transition beep is BEEP #$`(b_0 + 1)`$ at step $`s_{n+1} = t_{b_0 + 1}`$ (strictly after Round $`b_0`$ finishes), and $`2n + 2 = 2 b_0 + 2 \le 2 K_{b_0} + 2 < 4 K_{b_0} + 2 \le 1 + 2^i`$.
   - **State-Beeper (`58×2`, state `56`):** Set **$`n := 2 b_0`$**. By Lemma 3.2(b), state `56` is visited `0` times before BEEP #1, `0` times in all 59 core windows, and exactly `2` times inside each reflector (offsets `+8, +10`). Thus the first $`b_0`$ reflectors produce exactly $`2 b_0`$ visits to state `56`, and the $`(2 b_0 + 1)`$-st visit cannot occur until Reflector #$`(b_0 + 1)`$ at step $`s_{n+1} = t_{b_0 + 1} + 8 > t_{b_0 + 1}`$ (strictly after Round $`b_0`$ finishes), while $`2n + 2 = 4 b_0 + 2 \le 4 K_{b_0} + 2 \le 1 + 2^i`$.

   In both cases, on the one hand, by `R_cTower_exp_lower`, `R_mono_arg`, `R_cTower_mono_idx`, and `R_cTower_succ_ge` ([BuchholzOrdinals/Ordinal/Growth.lean#L461-L508](https://github.com/Mira-Cult/math/blob/e24839b60f47bc477791bd19253eeda98e2685b8/lean/buchholz-ordinals/BuchholzOrdinals/Ordinal/Growth.lean#L461-L508)):

   ```math
   \max(K,\, 2n + 2) \;\le\; 1 + 2^i \;\le\; R_{\mathrm{TB}}(\mathrm{cTower}(i), 1)
   ```

   ```math
   \Longrightarrow\; 2 s_{n+1} + 2 \;<\; R_{\mathrm{TB}}\big(\mathrm{cTower}(r),\; R_{\mathrm{TB}}(\mathrm{cTower}(i), 1)\big) \;\le\; R_{\mathrm{TB}}(\mathrm{cTower}(i + 1), 1).
   ```

   On the other hand, Round $`b_0`$ ($`b_0 \ge b_{\min}`$) launches $`(W_{\mathrm{launch}}^{(b_0)}, f_{b_0})`$ which has $`U_{m_{i+2}} = 0(\omega^{m_{i+2} + 1})`$ as a nonempty preorder prefix (since $`m_{b_0} \ge m_{i+2}`$). Because Round $`b_0`$ terminates, Lemma 4.1 yields a first turn inside Round $`b_0`$ at which $`U_{m_{i+2}}`$ is **exposed** with some **actual exposed effective fuel** $`k_{\mathrm{exp}} \ge 1`$. Applying **Lemma 4.4 directly at $`(r, k_0) = (i + 2,\; k_{\mathrm{exp}})`$** (requiring zero fuel monotonicity) and using determinism of $`\Phi_{\mathrm{TRUE}}`$ together with the trivial lower bound $`t_{b_0 + 1} \ge K_{b_0 + 1}`$ (each physical step writes at most `1` nonblank cell on the initially blank tape `0^∞`, and $`K_{b_0 + 1}`$ marks occupy the tape at step $`t_{b_0 + 1}`$):

   ```math
   s_{n+1} \;\ge\; t_{b_0 + 1} \;\ge\; K_{b_0 + 1} \;=\; G_{\mathrm{TRUE}}\big(W_{\mathrm{launch}}^{(b_0)},\; f_{b_0}\big) \;=\; G_{\mathrm{TRUE}}\big(U_{m_{i+2}},\; k_{\mathrm{exp}}\big) \;\ge\; R_{\mathrm{TB}}\big(\mathrm{cTower}(i + 2),\; 1\big) \;>\; R_{\mathrm{TB}}\big(\mathrm{cTower}(i + 1),\; 1\big).
   ```

   This contradicts $`2 s_{n+1} + 2 < R_{\mathrm{TB}}(\mathrm{cTower}(i + 1), 1)`$. Hence `Pi11CABI` cannot prove $`\varphi_M^{\mathrm{cnt}}`$ (nor $`\varphi_M^{\mathrm{inf}}`$, nor $`\neg \exists N\, \forall t \ge N\, \neg \mathrm{Ev}_M`$). $`\blacksquare`$

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
