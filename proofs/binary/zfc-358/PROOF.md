# A 358-State Binary Contextual-DAG ZFC Diagonalizer: Construction, Super-Clock Anti-Vacuity, Soundness, and Eventual Dominance

maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## 1. Overview and Machine Summary

This document gives a self-contained mathematical specification and correctness proof for `zfc_diag.tm` (`zfc_diag.tbl`), a **358-state, 2-symbol** blank-tape Turing machine implementing a $`V_{2h}`$ rank-reflection `ZFC` diagonalizer on a Contextual-DAG unary register machine.

| Property | Flagship (`zfc_diag`) | Smoke Twin `B = 1` (`zfc_diag_smoke_b1`) | Smoke Twin `B = 2` (`zfc_diag_smoke_b2`) |
|---|---|---|---|
| **Total Blank-Tape States** | **`358`** (`3` boot + `46` core + `309` decoder) | **`351`** (`3` + `46` + `302`) | **`351`** (`3` + `46` + `302`) |
| **Defined Transitions / Unique HALT** | `715` defined / **`1`** HALT at `(349, 0)` (`---` / `1RZ`) | `701` / **`1`** HALT `(341, 0)` (`---` / `1RZ`) | `701` / **`1`** HALT `(342, 0)` (`---` / `1RZ`) |
| **Reachability / DAG Nodes / Sites** | `358/358` (`100%`) / `321` int (`316` main + `5` boot) / `10,965` sites | `351/351` / `313` int / `10,897` sites | `351/351` / `314` int / `10,898` sites |
| **Max DAG Depth / Warm-Up Safety** | `max_depth = 74`, `W = 75` at step `16,843` (`min_W_margin = +10`) | `max_depth = 74`, `W = 75` at step `16,555` (`+10`) | `max_depth = 74`, `W = 75` at step `16,555` (`+10`) |
| **Blank-Tape `BB(3)` Self-Boot (`pr5`)** | `4,547` TM steps $`\to`$ `(root=49, pc=0, W=28, regs=[0]*14)` | `4,547` TM steps $`\to`$ `(root=49, pc=0, W=28, [0]*14)` | `4,547` TM steps $`\to`$ `(root=49, pc=0, W=28, [0]*14)` |
| **Super-Clock Bound** | $`B' = h^{f^{44}(0)}(0) > 2 \uparrow\uparrow (2 \cdot f^{44}(0) + 2) > 2 \uparrow\uparrow (2^{2^{44}})`$ | $`B = 1`$ (halts in `83,715` TM steps, `R_N = 1`) | $`B = 2`$ (halts in `150,837` TM steps, `R_N = 2`) |
| **Exact Output on Blank Tape** | $`R_N = D^{B'}(0)`$ (assuming `1-Con(ZFC)`, steps $`\gg D^{B'}(0)`$) | $`R_N = D^1(0) = 1`$, `W_final = 201`, `0` debris | $`R_N = D^2(0) = 2`$, `W_final = 254`, `0` debris |
| **SAT Minimality Certificate** | Proved UNSAT at `357` states (CDCL + `1,042`-edit CEGAR) | Proved UNSAT at `350` states | Proved UNSAT at `350` states |
| **SHA-256 (`.tbl` / `.tm`)** | `72ae2927...039eaa` / `29eb6c3c...8218da` | `308dbe8b...10cf4a` / `b0a85cfa...2795a2` | `b7785259...53a459` / `5a476257...e22d30` |

**Headline Claims (Precisely Scoped):**
1. **Conditional Halting (Theorem 2):** Assuming arithmetic `1-Con(ZFC)` (or $`\neg\mathrm{Con}(\mathrm{ZFC})`$, see the full trichotomy in Section 5.1), `zfc_diag.tm` halts cleanly from the all-zero blank tape at its unique global HALT transition `(349, 0)` (canonical `1RZ` in extended TNF, `---` in `.tbl`), leaving final register value $`R_N = D^{B'}(0)`$ and all other 13 registers equal to `0` with zero tape debris.
2. **Non-Vacuous True-Tetration Super-Clock (Theorem 1 / Section 3):** The compiled super-clock computes $`B' = h^{f^{44}(0)}(0) > 2 \uparrow\uparrow (2^{2^{44}}) \gg 2 \uparrow\uparrow (2^{65536})`$. We prove constructively via a kernel-checked `C_NEQ + G_B2` Hilbert derivation of $`\Theta_{\mathrm{HF}}(\bot)`$ (`code = 0`, witness $`v_0 = \emptyset \in V_1`$) that the smallest matching index $`k^*`$ satisfies $`k^* < 2^{2^{2^{32}}} < 2 \uparrow\uparrow 7 \ll 2 \uparrow\uparrow (2^{2^{44}}) < B'`$. Hence `zfc_diag.tm` is mathematically guaranteed to verify genuine `ZFC` proofs and enter `search_vh` on blank tape.
3. **Eventual Unary Dominance (Theorem 3):** Assuming `1-Con(ZFC)`, the single-step diagonalizer $`D : \mathbb{N} \to \mathbb{N}`$ iterated $`B'`$ times by `zfc_diag.tm` eventually dominates every `ZFC`-provably-total computable unary function: $`\forall f`$ `ZFC`-provably total, $`\exists N_0 \in \mathbb{N}\;\forall n \ge N_0,\; D(n) > f(n)`$. *(We explicitly do **not** claim an unproved pointwise inequality $`D^{B'}(0) > \mathrm{BB}_{\mathrm{ZFC}}(B')`$ at the identical index $`B'`$.)*

---

## 2. Exact Formula Coding, Syntactic Templates, and Machine Architecture

### 2.1 Formula Coding (`C_NEQ + G_B2`) and Totalized Proof Runner

All formulas use the Gödel coding of the `C_NEQ + G_B2` Hilbert calculus (matching the MIT-licensed `ZF171` / `zf_173` formalization: `Calculus.lean`, `CGB2Calc.lean`, `CProofArith.lean`, `TreeData.lean`, verified bit-for-bit on literal integers in Suite 2 of `verify_zfc_diag.py`):
- Triangular number $`\mathrm{tri}(n) = n(n+1)/2`$, Cantor pairing $`\mathrm{cPair}(x, y) = \mathrm{tri}(x + y) + y`$, inverse $`\mathrm{cUnpair}(n) = (x, y)`$.
- Atoms `< 4`: `cF = 2` ($`\bot`$), `1` ($`\bot`$), `0, 3` ($`\top \equiv \bot \to \bot`$).
- Compound codes `>= 4` (`MUL4P4` swapped coding):

```math
\mathrm{cI}(a, b) = 4\,\mathrm{cPair}(b, a) + 4 \;\; (a \to b), \qquad \mathrm{cQ}(x, a) = 4\,\mathrm{cPair}(x, a) + 5 \;\; (\forall v_x.\, a),
```

```math
\mathrm{cM}(a, b) = 4\,\mathrm{cPair}(b, a) + 6 \;\; (v_b \notin v_a), \qquad \mathrm{cE}(a, b) = 4\,\mathrm{cPair}(b, a) + 7 \;\; (v_a \neq v_b).
```

- Derived macros reused directly from the embedded 178-node `zf_173` DAG (`0` new internal nodes):

```math
\mathrm{SubQ}(a, d, h) :\equiv \mathrm{cQ}(a, \mathrm{cI}(\mathrm{cM}(h, a), \mathrm{cM}(d, a))) \equiv \forall v_a.\, (v_a \notin v_h \to v_a \notin v_d) \qquad (v_d \subseteq v_h),
```

```math
\mathrm{A34Left}(a, d, h) :\equiv \mathrm{cQ}(a, \mathrm{cI}(\mathrm{cM}(a, h), \mathrm{cM}(a, d))) \equiv \forall v_a.\, (v_h \notin v_a \to v_d \notin v_a).
```

- **Proof-word runner `run_proof_word(p)`:** Starting from $`(t, w, d, h) = (0, 0, 0, 0)`$ with proof code $`p`$ in `R_PL`, while `R_PL > 0`, pop $`(\mathrm{tag}, \mathrm{pl}) := \mathrm{cUnpair}(\mathrm{pl})`$ and execute:
  - `tag = 0` (`SHIFT`): set $`t := h`$ and $`(h, w) := \mathrm{cUnpair}(w)`$.
  - `tag = 1` (`MP`): pop $`(x, \mathrm{pl})`$, set $`d := d + x`$, and if $`h = \mathrm{cI}(t, d)`$ then set $`t := d,\; w := \mathrm{cPair}(0, w),\; h := 0`$, else set $`t := 0,\; h := 0`$.
  - `tag = a + 2` (`AX`): pop $`(y, \mathrm{pl})`$ and $`(x, \mathrm{pl})`$, set $`u := d,\; d_2 := u + x,\; h_2 := h + y`$, and push $`t`$, $`\mathrm{cQ}(u, h)`$, $`\mathrm{cAxA7}(a, d_2, h_2, u)`$, $`\mathrm{cAxA2}(d_2, h_2)`$, $`\mathrm{cAxA5}'(a, d_2, h_2)`$, $`\mathrm{cAxA16}(a, d_2, h_2)`$ onto $`w`$. If $`a = d_2`$, fall through into `MP` (popping $`x_f`$ into $`d`$ and setting $`t := 0, h := 0`$). Otherwise, if $`a = h_2`$, set $`t := 0, d := 0, h := 0`$. Otherwise set $`t := \mathrm{cAxG}(a, d_2, h_2), d := 0, h := 0`$.
  Upon `R_PL == 0`, clear $`(w, d, h)`$ via 1-edge `clrDec` and return $`t`$ in `R_T`.

**Lemma 0 (Exact Soundness and Trailing-Zero Completeness of `run_proof_word`).**
1. *Soundness:* For every $`p \in \mathbb{N}`$, `CGB2Proof(run_proof_word(p))` holds (every transition preserves stack validity under `ax0, A16, A5', A2, A7, G, MP, GEN`, including the `a = d2` fall-through into `MP`).
2. *Completeness:* For every $`c \in \mathbb{N}`$ with `CGB2Proof c`, there exists $`p \in \mathbb{N}`$ with $`\mathrm{run\_proof\_word}(p) = c`$.
   *Proof.* If $`c = 0`$, take $`p = 0`$. Otherwise, given a derivation of $`c`$, compile `cId(c)` ($`c \to c`$), push it via `cWordPA`, compile the derivation of $`c`$, restore `cI(c, c)` into $`h`$ with $`t = c, d = 0`$ via `cWordLA`, and append the final command `MP(x = c)` (`[1, c]`). Because $`c > 0`$, the final list suffix encodes as $`\mathrm{cPair}(1, \mathrm{cPair}(c, 0)) \ge 1 > 0`$, avoiding any trailing-zero loss under `cPair(0, 0) = 0`. The final `MP` matches $`h = \mathrm{cI}(c, 0 + c)`$ and exits with `R_T = c`. $`\square`$

### 2.2 Pure-`{→, ∀, ∉, ⊥, ⊤}` Syntactic Templates

Every template built by `zfc_diag.tm` satisfies `CGB2Core.cPureMem = true` (zero `cE` atoms) and is verified symbolically against the literal compiled DAG in Suite 2 of `verify_zfc_diag.py`:

1. **Extensionality (`Ext`, closed, all `cM` arguments distinct):**

```math
\mathrm{Ext} \;\equiv\; \forall v_0.\,\forall v_1.\;\Big(\mathrm{SubQ}(2, 0, 1) \;\to\; \mathrm{SubQ}(2, 1, 0) \;\to\; \mathrm{A34Left}(2, 1, 0)\Big).
```

   In any model $`(V, E) \models \mathrm{CGB2Ax}`$, every $`x \in V`$ has a literal singleton $`\{x\}`$ (`GateModel/Hull.lean:exists_singleton`), so $`\mathrm{A34Left}(2, 1, 0)`$ implies literal equality $`v_0 = v_1`$.

2. **4-Variable Hereditary Finiteness Predicate (`HF**(0)`, $`\mathrm{FV} = \{v_0\}`$, all `cM` arguments distinct):**

```math
\mathrm{HF}^{**}(v_0) \;\equiv\; \forall v_3.\;\Bigg(\forall v_0.\,\forall v_1.\;\Big(v_0 \notin v_3 \to \big(\forall v_2.\, \neg\mathrm{SubQ}(0, 2, 1) \to v_2 \notin v_0\big) \to v_1 \notin v_3\Big)\Bigg) \;\to\; \Big(\forall v_1.\, v_0 \notin v_3 \to v_1 \notin v_3\Big).
```

   Classically, this states: for every nonempty $`v_3`$ closed under the rule $`(v_1 \in v_3 \land \forall v_2 \in v_0.\, v_2 \subseteq v_1) \to v_0 \in v_3`$, we have $`v_0 \in v_3`$. Inside $`\mathrm{SubQ}(0, 2, 1)`$, $`v_0`$ is locally bound, while in the right consequent $`\forall v_1.\,(v_0 \notin v_3 \to v_1 \notin v_3)`$, $`v_0`$ is the sole free variable.

3. **2-Variable Alternating von Neumann Rank Predicate (`InV_{2h}(0)`, $`\mathrm{FV} \subseteq \{v_0\}`$, all `cM` arguments distinct):**

```math
\mathrm{InV}_0(v_0) :\equiv \bot, \qquad \mathrm{InV}_{2k+1}(v_1) :\equiv \forall v_0.\,(\neg\mathrm{InV}_{2k}(v_0) \to v_0 \notin v_1), \qquad \mathrm{InV}_{2k+2}(v_0) :\equiv \forall v_1.\,(\neg\mathrm{InV}_{2k+1}(v_1) \to v_1 \notin v_0).
```

   By external induction on $`m = 0, \dots, 2h`$, $`\mathrm{InV}_{m+1}(v) \iff v \subseteq V_m \iff v \in V_{m+1}`$.

4. **5-Command Guaranteed-$`\Delta_0`$ Formula Generator (`gen_delta0(code)`):**
   Starting with $`t = \bot`$ (`cF = 2`), stack $`w = 0`$, $`D = H = M = 0`$, while `R_PL > 0`, pop $`(\mathrm{cmd}, \mathrm{pl}) := \mathrm{cUnpair}(\mathrm{pl})`$ and execute:
   - `cmd = 0`: push $`t`$ onto $`w`$ and set $`t := \bot`$.
   - `cmd = 1`: pop $`a`$ from $`w`$ (`0 = ⊤` if empty) and set $`t := \mathrm{cI}(a, t)`$.
   - `cmd = 2`: push $`t`$ onto $`w`$ and set $`t := \mathrm{cM}(D, H)`$ ($`v_H \notin v_D`$).
   - `cmd = 3` (Bounded $`\forall`$): update $`H := H + D + 1`$, $`M := M + 1`$, $`t := \mathrm{cQ}(H, \mathrm{cI}(t, \mathrm{cM}(D, H)))`$ ($`\forall v_H \in v_D.\, \neg t`$), and reset $`H := 0`$.
   - `cmd = 4 + s` ($`s \ge 0`$): set $`H := D`$, $`D := s`$, and $`M := M + s`$.
   - **Fresh Subset Closure (`Close_M`):** Set $`A := M + 1`$ (strictly fresh), and for $`k = 1, \dots, M`$:

```math
t \;:=\; \forall v_k.\; \big(\neg t \;\to\; \neg\mathrm{SubQ}(M + 1, k, 0)\big) \qquad (\forall v_k \subseteq v_0.\, t).
```

   - **Structural Invariants:** At every step $`D + H \le M`$, every variable index in $`t`$ or $`w`$ is $`\le M`$, every `cmd = 3` quantifier binds $`x = H + D + 1 > D = y \ge 0`$ (never shadowing $`v_0`$ and blocking $`x \in x`$ bounding), and after `Close_M`, $`\mathrm{FV}(\mathrm{gen\_delta0}(\mathrm{code})) \subseteq \{v_0\}`$ for every $`\mathrm{code} \in \mathbb{N}`$.
   - **Expressive Completeness:** Given any $`\Delta_0`$ formula $`\Phi(v_0)`$ with $`\mathrm{FV}(\Phi) \subseteq \{v_0\}`$, alpha-rename every bound quantifier at nesting depth $`d \ge 1`$ to $`v_d`$. Then every bounding variable $`v_y`$ in scope satisfies $`y \le d - 1 < d = x`$, so $`\forall v_x \in v_y.\,\psi`$ is emitted by `[..., 0, 1, 4+(x-y-1), 4+y, 3]`, every distinct-variable atom $`v_a \notin v_b`$ (`cM(b, a)`) is emitted by `[4+a, 4+b, 2]`, and no non-`cF` formula ends in `cmd = 0` (zero trailing-zero loss).

5. **Matched Sentences:**

```math
\Theta_{\mathrm{HF}}(\phi) :\equiv \mathrm{Ext} \to \neg\forall v_0.\,(\mathrm{HF}^{**}(v_0) \to \phi), \qquad \Theta_{V_{2h}}(\phi) :\equiv \mathrm{Ext} \to \neg\forall v_0.\,(\mathrm{InV}_{2h}(v_0) \to \phi).
```

### 2.3 Register Bank, 5-Node `pr5` `BB(3)` Self-Booter, and Main Loop

- **14 Logical Registers & Physical Slot Map:** Logical registers `(R_NP, R_T, R_W, R_A, R_D, R_H, R_S1, R_S2, R_PL, R_CLK, R_N, R_PHI, R_M, R_SAV)` map to physical tape slots via `phys_reg = [9, 5, 0, 4, 12, 1, 13, 10, 7, 8, 11, 6, 2, 3]`, pinning the 4 boot-active registers `{R_W: 0, R_H: 1, R_D: 12, R_S1: 13}`.
- **3-State `BB(3)` Self-Booter + 5-Node `pr5` Right-Branch Cleanup:** Starting from an all-zero blank tape at state `0`, the 3-state Rado `BB(3)` self-booter writes `homeGuard = 0 1^6 0` in 14 steps and enters `core.chain_i[4]`. The 5-node right-branch `boot_side` (`node(node(N_CLR_T, node(N_CLR_T, fast_copy_add(R_D, R_H))), node(pr, continue_to(3)))`, adding exactly `+5` internal DAG nodes over the `316`-node `main_body`) allocates all 14 unary register slots, clears the boot registers via `fast_copy_add(R_D, R_H)` and `pr`, and jumps via `continue_to(3)` directly to canonical `(root = 49, pc = 0, W = 28, regs = [0]*14)` in exact **`4,547` TM steps** with zero tape debris. During execution from `pc = 0`, `main_body` terminates at its unique `HALT` leaf and never re-enters `boot_side`.
- **Dynamic Window Monotonicity & Warm-Up Safety:** Across all `8,345` reachable main sites, `INC` and nonzero `DEC` strictly increase the decoded window width ($`\Delta W = +1`$), while zero `DEC` and `JMP` preserve it ($`\Delta W = 0`$). On blank tape, the first `N_T_P4 + N_MKI` warm-up expands $`W`$ monotonically from `28` to `75 > max_depth = 74` by step `16,843`, maintaining `W - path_len >= +10` at every intermediate canonical visit.
- **Outer Loop ($`B'`$ iterations of $`n \leftarrow D(n)`$ from $`n = 0`$):**
  1. Set $`k_{\mathrm{rem}} := n + 1`$, $`n_{\mathrm{next}} := n + 1`$.
  2. For $`k = n, n - 1, \dots, 0`$: unpair $`(p, \mathrm{code}) := \mathrm{cUnpair}(k)`$ and compute $`t := \mathrm{run\_proof\_word}(p)`$. If $`t > 0`$, compute $`\phi := \mathrm{gen\_delta0}(\mathrm{code})`$. If $`t = \Theta_{\mathrm{HF}}(\phi)`$, enter **`search_vh`**: for $`m = 0, 1, 2, \dots`$, increment $`n_{\mathrm{next}} := n_{\mathrm{next}} + 1`$, unpair $`(q, h) := \mathrm{cUnpair}(m)`$, run $`t_2 := \mathrm{run\_proof\_word}(q)`$, and exit `search_vh` when $`t_2 = \Theta_{V_{2h}}(\phi)`$.
  3. After $`B'`$ outer iterations, execute the unique global `HALT` transition `(349, 0)` with $`R_N = D^{B'}(0)`$ and all other 13 registers equal to `0`.

---

## 3. True-Tetration Super-Clock $`B'`$ and Constructive Anti-Vacuity Proof ($`k^* \ll B'`$)

### 3.1 Why a Single Quadratic-Iteration Clock Is Vacuous

Let $`f(t) := \mathrm{cI}(0, t) = 4\,\mathrm{cPair}(t, 0) + 4 = 2t^2 + 2t + 4`$. Because `run_proof_word(p)` decodes a right-nested Cantor-pair list `p = encode_list([c_0, ..., c_{L-1}])` where each nesting step roughly squares the accumulator, any list of length $`L`$ satisfies $`p \ge g^{L-1}(1)`$ with $`g(y) = y(y+3)/2`$.
- A single 44-iteration clock $`B_{\mathrm{single}} = f^{44}(0)`$ has $`\log_2 \log_2(B_{\mathrm{single}}) \approx 44.6952`$, which caps every $`k = \mathrm{cPair}(p, \mathrm{code}) < B_{\mathrm{single}}`$ at list length **`L <= 45`**.
- Even a 1-`MP` propositional lemma (`gb2_luk2(0,0,0,0,0)`) compiled via `Calculus.lean` requires **`L = 56 > 45`** list integers, and $`\Theta_{\mathrm{HF}}(\bot)`$ alone has `208,179` bits. Consequently, no $`k < f^{44}(0)`$ can ever match $`\Theta_{\mathrm{HF}}(\mathrm{gen\_delta0}(\mathrm{code}))`$, making $`B_{\mathrm{single}}`$ vacuous.
- Moreover, merely applying `step_sav` twice ($`f^{f^{44}(0)}(0)`$) still yields only a double exponential in $`f^{44}(0)`$: $`f^{f^{44}(0)}(0) \approx 2^{2^{f^{44}(0)}} < 2 \uparrow\uparrow 8`$, which remains strictly below $`2 \uparrow\uparrow (2^{65536})`$.

### 3.2 Exact True-Tetration Super-Clock $`B' = h^{f^{44}(0)}(0)`$

To achieve genuine tetration height exceeding $`2^{2^{44}}`$ while reusing existing DAG subtrees (`move_add(R_T, R_SAV)` and `dec(R_SAV)` from `swap_sav_pl_t`, `N_MKI` from `zf_173`, and `move_add(R_T, R_CLK)`), `build_clock("flagship")` defines:

```math
\mathrm{step\_sav} :\equiv \mathrm{move\_add}(R_T, R_{\mathrm{SAV}});\; \mathrm{while\_dec}(R_{\mathrm{SAV}}, \mathrm{N\_MKI}), \qquad \mathrm{body} :\equiv \mathrm{N\_MKI};\; \mathrm{step\_sav},
```

```math
\mathrm{init\_clock} :\equiv \mathrm{N\_T\_P4};\; \mathrm{body};\; \mathrm{move\_add}(R_T, R_{\mathrm{CLK}});\; \mathrm{while\_dec}(R_{\mathrm{CLK}}, \mathrm{body});\; \mathrm{move\_add}(R_T, R_{\mathrm{CLK}}).
```

**Register-Disjointness Invariant:** `N_MKI` touches only `{R_T, R_W, R_S1, R_S2}`, leaving `R_SAV` and `R_CLK` strictly untouched. Therefore, starting from `W = 0, SAV = 0` and any `T = t`, `body` computes:
1. `N_MKI`: $`T \mapsto \mathrm{cI}(0, t) = f(t)`$ ($`W = 0`$).
2. `move_add(R_T, R_SAV)`: $`\mathrm{SAV} := f(t),\; T := 0`$.
3. `while_dec(R_SAV, N_MKI)`: iterates $`T \mapsto f(T)`$ exactly $`f(t)`$ times starting from $`T = 0`$, ending with $`\mathrm{SAV} = 0, W = 0`$ and

```math
T \;=\; h(t) \;:=\; f^{f(t)}(0).
```

Executing `init_clock` from post-boot `regs = [0]*14` proceeds through five stages:
1. `N_T_P4`: $`T := 4`$.
2. First `body`: `N_MKI` maps $`4 \mapsto f(4) = 44`$, then `step_sav` iterates $`f`$ exactly `44` times from $`0`$, producing $`K := f^{44}(0)`$ in `R_T`.
3. First `move_add(R_T, R_CLK)`: sets $`R_{\mathrm{CLK}} := K = f^{44}(0)`$ and $`T := 0`$.
4. `while_dec(R_CLK, body)`: applies $`T \mapsto h(T)`$ exactly $`K`$ times starting from $`T = 0`$, yielding $`T = h^K(0) = h^{f^{44}(0)}(0)`$ and $`R_{\mathrm{CLK}} = 0`$.
5. Final `move_add(R_T, R_CLK)`: places $`B' := h^{f^{44}(0)}(0)`$ in `R_CLK`, leaving all other 13 registers strictly equal to `0`.

**Proposition 1 (Strict Tetration Lower Bound on $`B'`$).**

```math
B' \;=\; h^{f^{44}(0)}(0) \;>\; 2 \uparrow\uparrow \big(2 \cdot f^{44}(0) + 2\big) \;>\; 2 \uparrow\uparrow \big(2^{2^{44}}\big) \;\gg\; 2 \uparrow\uparrow \big(2^{65536}\big).
```

*Proof.* Recall $`2 \uparrow\uparrow 0 = 1`$ and $`2 \uparrow\uparrow (n+1) = 2^{2 \uparrow\uparrow n}`$, so $`2 \uparrow\uparrow 4 = 65{,}536`$.
1. First, $`f^1(0) = 4 = 2^{2^1}`$ and $`f^2(0) = 44 > 2^{2^2}`$. Since $`f(t) = 2t^2 + 2t + 4 > 2t^2`$ for all $`t \ge 1`$, induction gives $`f^k(0) > 2^{2^k}`$ for every $`k \ge 2`$. In particular, $`K = f^{44}(0) > 2^{2^{44}}`$, and for every $`t \ge 0`$ (as $`f(t) \ge 4 \ge 2`$),

```math
h(t) = f^{f(t)}(0) > 2^{2^{f(t)}} = 2^{2^{2t^2 + 2t + 4}} > 2^{2^t}.
```

2. Directly computing the first four iterates gives $`f^3(0) = 3{,}964`$ and $`h^1(0) = f^4(0) = 31{,}434{,}524 > 65{,}536 = 2 \uparrow\uparrow 4 = 2 \uparrow\uparrow (2 \cdot 1 + 2)`$.
3. By induction on $`m \ge 1`$: if $`h^m(0) > 2 \uparrow\uparrow (2m + 2)`$, then

```math
h^{m+1}(0) = h(h^m(0)) > 2^{2^{h^m(0)}} > 2^{2^{2 \uparrow\uparrow (2m+2)}} = 2 \uparrow\uparrow (2m + 4) = 2 \uparrow\uparrow (2(m+1) + 2).
```

Setting $`m = K = f^{44}(0) > 2^{2^{44}}`$ yields $`B' > 2 \uparrow\uparrow (2 \cdot f^{44}(0) + 2) > 2 \uparrow\uparrow (2^{2^{44}})`$. $`\square`$

### 3.3 Exact Admitted List-Length Bound and Kernel-Verified Anti-Vacuity Certificate ($`k^* \ll B'`$)

**Lemma (Cantor-Pair List Upper Bound).** For any list $`[c_0, \dots, c_{L-1}]`$ of length $`L`$ with $`\max_i c_i \le M`$ ($`M \ge 1`$) and any $`\mathrm{code} \le M`$, setting $`p = \mathrm{encode\_list}([c_0, \dots, c_{L-1}])`$ and $`k = \mathrm{cPair}(p, \mathrm{code})`$ satisfies:

```math
4 \cdot \mathrm{cPair}(a, b) \le (4 \max(a, b))^2 \quad (\max(a, b) \ge 1) \implies p \le \frac{1}{4}(4M)^{2^L}, \qquad k \le (4M)^{2^{L+1}},
```

and hence

```math
\log_2 \log_2(k) \;\le\; L + 1 + \log_2 \log_2(4M).
```

Since $`\log_2 \log_2(B') > 2 \uparrow\uparrow (2 \cdot f^{44}(0)) > 2 \uparrow\uparrow (2^{2^{44}})`$, the super-clock $`B'`$ admits **every** proof-word index $`k`$ whose compiled list length $`L`$ and maximum argument $`M`$ satisfy $`L + 1 + \log_2 \log_2(4M) \le 2 \uparrow\uparrow (2^{2^{44}})`$.

**Constructive Anti-Vacuity Proof (100% Raw-Kernel-Checked Witness at `code = 0`):**
To prove unconditionally that `zfc_diag.tm` verifies real `ZFC` proofs and enters `search_vh` on blank tape, we construct explicit `C_NEQ + G_B2` Hilbert derivations of both $`\Theta_{\mathrm{HF}}(\bot)`$ (`code = 0`, witness $`v_0 = \emptyset \in V_1`$) and its matching rank witness $`\Theta_{V_2}(\bot)`$ (`h = 1`), verified step-by-step through the raw 8-rule `C_NEQ + G_B2` kernel (after uniformly verifying all 12 Łukasiewicz propositional schemas `cId, cK, cB, cPeirce, cDni, luk29, cSwap, cBp, cContr, cS, cExFalso, cDne` on opaque atoms $`(P, Q, R)`$ through the same raw kernel) and compiled via `Calculus.lean:compile_cGB2Proof` plus the valid `cId(goal)` Lemma 0(2) non-zero-ending `MP` wrapper.

Because any concrete instantiation of a propositional schema could equate `a == d` on an `AX` step (emitting `4` list integers instead of `3`), the table below reports the 100%-conservative worst-case compiled list length $`L^*_{\mathrm{wc}}`$ charging `4` list integers on every schema `AX` step together with the valid `cId(goal)` Lemma 0(2) wrapper (noting that under $`2 \uparrow\uparrow 4 = 65{,}536`$, $`2 \uparrow\uparrow 6 = 2^{2^{65{,}536}}`$, and $`2 \uparrow\uparrow 7 = 2^{2^{2^{65{,}536}}}`$, both bounds satisfy $`2^{2^{2^{32}}} < 2 \uparrow\uparrow 7`$):

| Concrete Target / Benchmark | Proof Status | Conservative Compiled List Length $`L^*_{\mathrm{wc}}`$ | $`\log_2 \log_2(k)`$ Bound | Comparison vs $`B' > 2 \uparrow\uparrow (2^{2^{44}})`$ |
|---|---|---|---|---|
| `gb2_luk2(0,0,0,0,0)` (1-`MP` prop lemma) | Executed continuously on decompiled RM | `56` | `~62` ($`k \approx 2^{2^{62}}`$) | $`k \ll B'`$ (already exceeded old $`B_{\mathrm{single}}`$) |
| **$`\Theta_{\mathrm{HF}}(\bot)`$ (`code = 0`, witness $`\emptyset \in V_1`$)** | **100% raw-kernel verified (`40,631` DAG steps)** | **$`L^*_{\mathrm{wc}} = 3{,}456{,}146{,}931`$** ($`C^* \le 2.31 \times 10^9`$) | **$`< 3.4562 \times 10^9 < 2^{32}`$** | **$`k^* < 2^{2^{2^{32}}} < 2 \uparrow\uparrow 7 \ll 2 \uparrow\uparrow (2^{2^{44}}) < B'`$** |
| **$`\Theta_{V_2}(\bot)`$ (`h = 1`, matching rank witness)** | **100% raw-kernel verified (`36,998` DAG steps)** | **$`L^*_{\mathrm{wc}} = 3{,}114{,}311{,}760`$** ($`C^* \le 2.08 \times 10^9`$) | **$`< 3.1144 \times 10^9 < 2^{32}`$** | **$`m^* < 2^{2^{2^{32}}} < 2 \uparrow\uparrow 7 \ll 2 \uparrow\uparrow (2^{2^{44}}) < B'`$** |
| Standard `ZFC`-provable unary benchmarks (Ackermann, Goodstein, `TREE`, Kruskal, Loader) | Standard finite `ZFC` derivations ($`O(10^3\text{--}10^6)`$ ND steps) | $`L \ll 2 \uparrow\uparrow 10`$ (under `nd_to_cgb2` + `compile_cGB2Proof`) | $`\ll 2 \uparrow\uparrow 11`$ | $`k \ll 2 \uparrow\uparrow 13 \ll 2 \uparrow\uparrow (2^{2^{44}}) < B'`$ |

**Corollary (Anti-Vacuity):** For `code = 0`, $`\mathrm{gen\_delta0}(0) = \bot`$, and using the valid `cId(goal)` Lemma 0(2) wrapper and conservative worst-case `AX = 4` list-integer count ($`L^*_{\mathrm{wc}} = 3{,}456{,}146{,}931 < 2^{32}`$, $`\log_2 M_{\max} \le 1.6351 \times 10^{26}`$), there exists a concrete proof word $`p^*`$ with $`\mathrm{run\_proof\_word}(p^*) = \Theta_{\mathrm{HF}}(\bot)`$ and $`k^* = \mathrm{cPair}(p^*, 0) < 2^{2^{2^{32}}} < 2 \uparrow\uparrow 7 \ll 2 \uparrow\uparrow (2^{2^{44}}) < B'`$. Thus, within the first $`k^* + 1 \ll B'`$ outer iterations from the blank tape, `zfc_diag.tm` is guaranteed to verify $`\Theta_{\mathrm{HF}}(\bot)`$, enter `search_vh`, and locate a matching rank-reflection proof $`\Theta_{V_{2h}}(\bot)`$ (with $`L^*_{\mathrm{wc}} = 3{,}114{,}311{,}760 < 2^{32}`$ and $`m^* < 2^{2^{2^{32}}} < 2 \uparrow\uparrow 7 \ll B'`$).

---

## 4. Theorem 1: $`\Sigma^0_1`$ Faithfulness and the `cM(k, k)` Congruence Proof

**Lemma 1 (Soundness to `ZFC`).** *If `CGB2Proof c`, then for every assignment $`s : \mathbb{N} \to V`$, `ZFC` proves $`\mathrm{Holds}(\in, s, \mathrm{cgbDec}(c))`$.*
*Proof.* Directly formalized in `ZF171/Interpretation/StandardSoundness.lean` (`rules_sound`, `standard_sound`): every axiom of `C_NEQ + G_B2` is valid in `(ZFSet, ∈)` under every assignment (using Replacement, Union, and AC for witness hulls), and `MP`/`GEN` preserve validity. $`\square`$

**Lemma 2 (Marked-to-Unmarked Transitive Copy $`H_V \cong V_\omega^{W_Q}`$ Inside Models of `CGB2Ax + Ext`).**
*Let $`(V, E) \models \mathrm{CGB2Ax} + \mathrm{Ext}_{\mathrm{FO}}`$. By `FoundationGate.lean`, `GateHull V` holds, $`e = \emptyset \in V`$ is unique, and $`W_Q := \mathrm{WFPart}(Q(e)) \models \mathrm{ZF}`$ (hence $`L^{W_Q} \models \mathrm{ZFC}`$ with $`V_\omega^{L^{W_Q}} = V_\omega^{W_Q}`$). Using only `GateHull.hull` and marked Separation `GateModel/Hull.lean:select` (no unmarked Separation on $`V`$ is needed), there exists a definable injective $`\in`$-isomorphism $`\iota : (V_\omega^{W_Q}, \in^{W_Q}) \xrightarrow{\sim} (H_V, \in^V)`$ onto a transitive subclass $`H_V \subseteq V`$ such that:*
1. *Full Extensionality:* Every $`x \in V`$ has a literal singleton (`exists_singleton`), so $`\mathrm{A34Left}`$ implies literal equality and $`(V, E)`$ satisfies first-order Extensionality.
2. *Stage-by-Stage Encoding:* Fix a marked representative $`B \in V`$ of $`V_\omega^{W_Q} \in W_Q`$. For every $`k \in \omega^{W_Q}`$, there exists a set $`f_k \in V`$ of Kuratowski pairs $`(m, a)`$ ($`m \in B`$ representing $`Q.\mathrm{mk}(m) \in V_k^{W_Q}`$) defining $`\iota \upharpoonright V_k^{W_Q}`$ uniquely and transitively: $`y \in^V \iota(\tilde{x}) \iff \exists \tilde{z} \in^{W_Q} \tilde{x}.\, y = \iota(\tilde{z})`$.
   *Proof.* Define $`\mathrm{GoodStage}(k, f)`$ asserting that $`f \in V`$ covers $`V_k^{W_Q}`$, respects $`\mathrm{Eqv}(e)`$ on the first coordinate, and satisfies the transitivity equivalence. Uniqueness and injectivity follow by Foundation in $`W_Q`$ (`Hull.lean:select` with parameters $`f_1, f_2`$) and `Ext` in $`V`$. For existence, form $`E := \{k \in \omega^{W_Q} : \neg\exists f \in V.\, \mathrm{GoodStage}(k, f)\} \in W_Q`$ via `select`. If $`E \neq \emptyset`$ with $`k_0 = \min E`$, then $`k_0 = k + 1`$ (since $`f_0 = \emptyset`$ works). Each $`\tilde{a} \in V_{k+1}^{W_Q}`$ of size $`r \ge 2`$ with internal bijection $`\tilde{g} : r \xrightarrow{\sim} \tilde{a}`$ has distinct images $`y_j = \iota_{f_k}(\tilde{g}(j))`$, so cyclic `GateHull.hull` on the functional relation $`R(u, v) :\equiv \exists j < r.\,(u = y_j \land v = y_{(j+1)\bmod r})`$ constructs $`a = \{y_j : j < r\} \in V`$. Applying the same cyclic `GateHull` over an internal bijection $`N \xrightarrow{\sim} V_{k+1}^{W_Q}`$ yields $`f_{k+1} \in V`$, contradicting $`k_0 \in E`$. $`\square`$
3. *$`\Delta_0`$ and Subset-Closure Absoluteness:* For every $`\phi = \mathrm{gen\_delta0}(\mathrm{code})`$ without self-membership `cM(k, k)` and every $`\tilde{x}_0 \in V_\omega^{W_Q}`$, $`(V, E) \models \phi(\iota(\tilde{x}_0)) \iff W_Q \models \phi(\tilde{x}_0) \iff L^{W_Q} \models \phi(\tilde{x}_0)`$.
   *Proof.* For any $`y \in V`$ with $`y \subseteq^V \iota(\tilde{x}_0)`$, `Hull.lean:select` with parameter $`y`$ forms $`\tilde{y} = \{\tilde{b} \in^{W_Q} \tilde{x}_0 : \iota(\tilde{b}) \in^V y\} \in V_\omega^{W_Q}`$, and `Ext` gives $`y = \iota(\tilde{y}) \in H_V`$. Structural induction preserves atoms, bounded $`\forall v_x \in v_y`$ ($`x > y`$), and `Close_M` ($`\forall v_k \subseteq v_0`$). $`\square`$
4. *Forward Adequacy of `HF**(0)`:* For every $`\tilde{x}_0 \in V_\omega^{W_Q}`$, $`(V, E) \models \mathrm{HF}^{**}(\iota(\tilde{x}_0))`$.
   *Proof.* Let $`U \in V`$ be nonempty ($`w_0 \in^V U`$) and satisfy the closure premise of $`\mathrm{HF}^{**}`$. Form $`F := \{k \in \omega^{W_Q} : \neg(\iota(V_k^{W_Q}) \subseteq^V U \land \iota(V_k^{W_Q}) \in^V U)\} \in W_Q`$ via `select` with parameter $`U`$. If $`k_0 = \min F = 0`$, closure gives $`\emptyset \in^V U`$ vacuously. If $`k_0 = k + 1`$, then $`w = \iota(V_k^{W_Q}) \in^V U`$ and every $`a \in^V \iota(V_{k+1}^{W_Q})`$ satisfies $`\forall z \in^V a.\, z \subseteq^V w`$, giving $`\iota(V_{k+1}^{W_Q}) \subseteq^V U`$ and then $`\iota(V_{k+1}^{W_Q}) \in^V U`$. Thus $`F = \emptyset`$ and $`H_V \subseteq U`$. $`\square`$
5. *Converse Characterization (`(V, E) ⊨ HF**(u) ⇔ u ∈ H_V`):* The class $`H_V`$ is itself a literal set in $`V`$ (`H_V ∈ V`), and for every $`u \in V`$, $`(V, E) \models \mathrm{HF}^{**}(u) \iff u \in H_V`$.
   *Proof.* First observe that our marked representative $`B \in V`$ of $`V_\omega^{W_Q}`$ satisfies $`B \notin H_V`$: for each $`n \in \omega^{W_Q}`$, $`B`$ contains a distinct representative $`m_n \in^V B`$ with $`Q.\mathrm{mk}(m_n) = n`$. If $`B = \iota(\tilde{b})`$ for a finite $`\tilde{b} \in V_\omega^{W_Q}`$, `select` would induce a surjection from a subset of finite $`\tilde{b}`$ onto infinite $`\omega^{W_Q}`$, impossible in $`W_Q \models \mathrm{ZF}`$. Now let $`g : \omega^{W_Q} \xrightarrow{\sim} V_\omega^{W_Q}`$ be the internal Ackermann bijection in $`W_Q`$ with $`g(0) = \emptyset`$, and define the definable relation on $`V`$ (with parameter $`B`$):

```math
R(x, y) \;\;:\equiv\;\; (x = B \land y = \emptyset) \;\lor\; \exists n \in \omega^{W_Q}.\;\big(x = \iota(g(n)) \land y = \iota(g(n+1))\big).
```

   Because $`B \notin H_V`$ and $`\iota \circ g`$ is injective, $`R`$ is strictly functional. Applying `GateHull.hull R B ∅` yields a set $`C \in V`$ satisfying:
   - $`\emptyset = \iota(g(0)) \in^V C`$ (by `IsHull.start`, since $`R(B, \emptyset)`$).
   - $`C \subseteq H_V`$ (by `IsHull.pred`, since every $`R`$-image lies in $`H_V`$).
   - $`H_V \subseteq C`$: forming $`S := \{n \in \omega^{W_Q} : \iota(g(n)) \notin^V C\} \in W_Q`$ via `select` with parameter $`C`$, if $`n_0 = \min S`$ then $`n_0 = n + 1`$ with $`z := \iota(g(n)) \in^V C`$. Applying `IsHull.cover` on $`z \subseteq^V z`$ and $`R(z, \iota(g(n+1)))`$ yields $`w \in^V C`$ with $`R(z, w)`$, forcing $`w = \iota(g(n+1)) \in^V C`$ by functionality of $`R`$.
   Hence $`C = H_V \in V`$ is a literal nonempty set in $`V`$. Moreover, $`H_V`$ satisfies the closure premise of $`\mathrm{HF}^{**}`$: if $`w = \iota(\tilde{w}) \in^V H_V`$ and $`\forall z \in^V a.\, z \subseteq^V w`$, then by (3) every $`z \in^V a`$ equals $`\iota(\tilde{z})`$ with $`\tilde{z} \in \mathcal{P}^{W_Q}(\tilde{w}) \in V_\omega^{W_Q}`$, so `select` forms $`\tilde{a} = \{\tilde{z} \in \mathcal{P}^{W_Q}(\tilde{w}) : \iota(\tilde{z}) \in^V a\} \in V_\omega^{W_Q}`$ and `Ext` gives $`a = \iota(\tilde{a}) \in H_V`$. Instantiating $`v_3 := H_V`$ in $`(V, E) \models \mathrm{HF}^{**}(u)`$ immediately yields $`u \in^V H_V`$. $`\square`$

**Lemma 2.5 (Self-Membership Atoms `cM(k, k)` in `C_NEQ + G_B2`).**
In `CGB2Core.lean`, `nd_to_cgb2` translates `ND CGB2Ax` proofs to `CGB2Proof (toCGB2 φ)` and `t_mt_mem` proves $`\neg\mathrm{cM}(q, p) \leftrightarrow \mathrm{toCGB2}(v_p \in v_q)`$ for distinct $`p \neq q`$. Because `cA34Q` and `cCoreQ` never invoke `cM(k, k)`, each variable index $`k`$ with a `cM(k, k)` occurrence behaves as an uninterpreted unary predicate $`P_k(v_k)`$ obeying `cVMQ`, `A7`, and `gb2_cT`:
1. **Distinct-Variable $`\phi`$:** Every atom of $`\Theta_{\mathrm{HF}}(\phi)`$ and $`\Theta_{V_{2h}}(\phi)`$ has $`p \neq q`$, so `t_mt_mem` proves `CGB2Proof(toCGB2(cgbDec c) ↔ c)` directly.
2. **Arbitrary $`\phi = \mathrm{gen\_delta0}(\mathrm{code})`$ (possibly containing `cM(k, k)`):** Suppose `CGB2Proof(Theta_HF(phi))` via a finite proof $`p`$, and let $`k_1, \dots, k_r`$ be the distinct indices with `cM(k_i, k_i)` occurring in $`\phi`$.
   - *Cantor Compactness & `1-Con(ZFC)`:* Inside `ZFC`, for every $`\vec{P} \in \mathcal{P}(V_\omega)^r`$, every step of $`p`$ is sound in $`(V, \in, \vec{P})`$ via `witnessHull` on the finitely many definable relations in $`p`$. Instantiating $`U := V_\omega`$ in $`\mathrm{HF}^{**}`$ gives $`\mathrm{ZFC} \vdash \forall \vec{P} \in \mathcal{P}(V_\omega)^r.\,\exists v_0 \in V_\omega.\,(V, \in, \vec{P}) \models \neg\phi(v_0)`$. Because every quantifier in $`\phi`$ is bounded $`\forall v_x \in v_y`$ ($`x > y`$) or $`\forall v_k \subseteq v_0`$, truth at $`v_0 \in V_{2h}`$ depends only on $`\vec{P} \upharpoonright V_{2h}`$. Compactness of Cantor space in `ZF` yields the pure $`\Sigma^0_1`$ sentence $`\mathrm{ZFC} \vdash \exists h \in \omega.\, S_\phi(h)`$, where $`S_\phi(h) :\equiv \forall \vec{P} : V_{2h} \to \{0, 1\}^r.\,\exists v_0 \in V_{2h}.\,(V_{2h}, \in, \vec{P}) \models \neg\phi(v_0)`$. Under `1-Con(ZFC)`, some standard $`h \in \mathbb{N}`$ satisfies $`S_\phi(h)`$.
   - *Congruence on Definable $`c \in V_{2h}`$:* For each $`k \in \{k_1, \dots, k_r\}`$ and $`c \in V_{2h}`$ with distinct-variable defining formula $`\mathrm{Is}_c(v_k)`$, set $`\sigma_{k,c} :\equiv \exists v_k.\,(\mathrm{Is}_c(v_k) \land \mathrm{cM}(k, k))`$. Then `C_NEQ + G_B2 + Ext` proves $`\forall v_k.\,(\mathrm{Is}_c(v_k) \to (\mathrm{cM}(k, k) \leftrightarrow \sigma_{k,c}))`$: the $`(\Rightarrow)`$ direction follows from `gb2_cT` (valid on all `cPureMem` formulas), and the $`(\Leftarrow)`$ direction applies `gb2_cHull(a, d, k)` with $`a = \ulcorner \mathrm{Is}_c(v_k) \land \mathrm{cM}(k, k)\urcorner > k`$ and $`d = a + 1`$, combining `cHB(a, k)`, `cHP(a, d, k)`, and distinct-variable uniqueness of $`c`$ under `Ext`.
   - *Finite Case-Split:* Splitting over all $`2^{r|V_{2h}|}`$ truth assignments $`\tau`$ to $`\{\sigma_{k, c}\}`$ via `axA7`, $`S_\phi(h)`$ supplies a witness $`c^* \in V_{2h}`$ for each $`\tau`$, and external induction on $`\phi`$ yields `CGB2Proof(Theta_{V_{2h}}(phi))`. $`\square`$

**Theorem 1 ($`\Sigma^0_1`$ Faithfulness).** *For every $`\phi = \mathrm{gen\_delta0}(\mathrm{code})`$ without `cM(k, k)`:*
1. $`\mathrm{ZFC} \vdash \exists x \in V_\omega.\, \neg\phi(x) \iff \mathrm{CGB2Proof}(\Theta_{\mathrm{HF}}(\phi))`$.
2. *For every standard $`h \in \mathbb{N}`$:* $`\mathrm{ZFC} \vdash \exists x \in V_{2h}.\, \neg\phi(x) \iff \mathrm{CGB2Proof}(\Theta_{V_{2h}}(\phi))`$.
*And for arbitrary $`\phi = \mathrm{gen\_delta0}(\mathrm{code})`$ (even containing `cM(k, k)`):*
3. *Under `1-Con(ZFC)`, $`\mathrm{CGB2Proof}(\Theta_{\mathrm{HF}}(\phi)) \implies \exists h \in \mathbb{N}.\, \mathrm{CGB2Proof}(\Theta_{V_{2h}}(\phi))`$.*

*Proof.* $`(1, 2, \Leftarrow)`$ follows from Lemma 1 (instantiating $`U := V_\omega`$ for (1), and external induction on $`0..2h`$ for (2)). $`(1, 2, \Rightarrow)`$ uses Lemma 2(1) to 2(4) on any model $`(V, E) \models \mathrm{CGB2Ax} + \mathrm{Ext}_{\mathrm{FO}}`$ to transfer a witness $`\tilde{x}_0 \in V_\omega^{L^{W_Q}}`$ (resp. $`V_{2h}^{L^{W_Q}}`$) to $`x_0 = \iota(\tilde{x}_0) \in H_V \subseteq V`$, followed by Gödel Completeness and Lemma 2.5(1). Part $`(3)`$ is Lemma 2.5(2). $`\square`$

---

## 5. Theorem 2: Conditional Halting and Metatheoretic Trichotomy

**Theorem 2.** *If `ZFC` is arithmetically 1-consistent ($`\Sigma^0_1`$-sound), then `zfc_diag.tm` halts cleanly from the all-zero blank tape at its unique global HALT transition `(349, 0)` with final output $`R_N = D^{B'}(0)`$ and zero tape debris.*

*Proof.*
1. By literal C99 simulation (Suites 6a and 7a), the 3-state `BB(3)` self-booter and 5-node `pr5` right-branch booter transition from blank tape `(q = 0, h = 0)` to canonical `(root = 49, pc = 0, W = 28, regs = [0]*14)` in `4,547` TM steps with zero debris. During `N_T_P4 + N_MKI`, $`W`$ increases monotonically to `75 > max_depth = 74` at step `16,843` (`min_W_margin = +10`). Because `init_clock` consists of finite decreasing `while_dec` loops on `R_SAV` and `R_CLK`, it terminates in finitely many steps with `R_CLK = B'` and all other 13 registers `0`.
2. In each of the $`B'`$ iterations of `outer_step`, `inner_step` tests finitely many $`k \in \{0, \dots, n\}`$. Both `run_proof_word(p)` and `gen_delta0(code)` are strictly decreasing loops on `R_PL` and `R_M` and always terminate.
3. Whenever `t = run_proof_word(p) == Theta_HF(phi)` with $`\phi = \mathrm{gen\_delta0}(\mathrm{code})`$, Lemma 0(1) yields `CGB2Proof(Theta_HF(phi))`.
4. By Theorem 1(3) (using `1-Con(ZFC)` and Lemma 2.5 for arbitrary `code`), there exists a standard $`h \in \mathbb{N}`$ such that `CGB2Proof(Theta_{V_{2h}}(phi))`.
5. By Lemma 0(2), there exists $`q \in \mathbb{N}`$ such that $`\mathrm{run\_proof\_word}(q) = \Theta_{V_{2h}}(\phi)`$.
6. Thus `search_vh` terminates at $`m \le \mathrm{cPair}(q, h)`$, adding $`m + 1`$ to `R_N`. Consequently $`D`$ is total on $`\mathbb{N}`$, all $`B'`$ outer iterations terminate, and `zfc_diag.tm` halts cleanly at `(349, 0)` with $`R_N = D^{B'}(0)`$. $`\square`$

### 5.1 Complete Metatheoretic Trichotomy

The blank-tape halting behavior of `zfc_diag.tm` separates cleanly into three metatheoretic regimes:
1. **`1-Con(ZFC)` holds:** `zfc_diag.tm` **HALTS** cleanly at `(349, 0)` with $`R_N = D^{B'}(0)`$, having verified genuine `ZFC` proofs ($`k^* < 2^{2^{2^{32}}} < 2 \uparrow\uparrow 7 \ll B'`$).
2. **`¬Con(ZFC)` (`ZFC` is inconsistent):** `CGB2Proof(Ext → ⊥)` holds, whence `CGB2Proof(Theta_{V_0}(phi))` (`h = 0`, since $`\mathrm{InV}_0(v_0) \equiv \bot`$) holds for every $`\phi`$. Every invocation of `search_vh` terminates at $`h = 0`$, so `zfc_diag.tm` **STILL HALTS** cleanly at `(349, 0)`.
3. **`Con(ZFC) ∧ ¬1-Con(ZFC)` (`ZFC` is consistent yet $`\Sigma^0_1`$-unsound):** If `ZFC` proves a false $`\Sigma^0_1`$ sentence $`\Theta_{\mathrm{HF}}(\phi)`$ whose proof index satisfies $`k < B'`$, then for every standard $`h \in \mathbb{N}`$ the finite check $`V_{2h} \models \forall x \in V_{2h}.\,\phi(x)`$ is true and hence provable in `ZFC`. By `Con(ZFC)` and Lemma 1, `CGB2Proof(Theta_{V_{2h}}(phi))` fails for every $`h \in \mathbb{N}`$, so `search_vh` **DIVERGES** and `zfc_diag.tm` never halts.

---

## 6. Theorem 3: Eventual Unary Dominance Over All `ZFC`-Provably-Total Functions

**Theorem 3.** *Assuming `1-Con(ZFC)`, for every computable function $`f : \mathbb{N} \to \mathbb{N}`$ provably total in `ZFC`, there exists $`N_0 \in \mathbb{N}`$ such that for every $`n \ge N_0`$, $`D(n) > f(n)`$.*

*Proof (Uniform Ackermann-Interval Bounded-Tableau Envelope).*
1. Let $`A : \mathbb{N} \to \mathbb{N}`$ be the strictly increasing Ackermann diagonal $`A(j) = \mathrm{Ack}(j, j)`$, which is `PA`-provably total and eventually dominates every primitive-recursive (in particular, every elementary $`\mathcal{E}^3`$) function.
2. Define the envelope function

```math
h_{\mathrm{env}}(j) \;:=\; 2 \cdot \Big(1 + \max_{i \le A(j+1)} f(i)\Big) + 2.
```

   Since both $`f`$ and $`A`$ are `ZFC`-provably total, `ZFC` proves that a fixed Turing machine $`M_h`$ computes $`h_{\mathrm{env}}(j)`$ for all $`j \in \omega`$.
3. Let $`\neg\Psi_h(u, v_0)`$ be a fixed pure-`{→, ∀_{x>y}, ∉, ⊥}` $`\Delta_0`$ formula (with $`\mathrm{FV} \subseteq \{u, v_0\}`$, every bounded quantifier satisfying $`x > y`$, and every atomic `cM(a, b)` having $`a \neq b`$) asserting that $`v_0 = \{u, \langle \text{tableau}, y \rangle\}`$ where $`\text{tableau}`$ is a Kuratowski-coded halting computation tableau of $`M_h`$ on von Neumann ordinal $`u`$ with output von Neumann ordinal $`y = h_{\mathrm{env}}(u)`$. By this choice of $`v_0`$, both $`u \in v_0`$ holds literally and $`\mathrm{rank}(v_0) > \mathrm{rank}(y) = h_{\mathrm{env}}(u)`$ for every witness $`v_0 \in V_\omega`$.
4. For each standard $`j \in \mathbb{N}`$, let $`\mathrm{Ord}_j(u)`$ be the $`O(j)`$-connective $`\Delta_0`$ formula $`\mathrm{IsOrd}(u) \land \mathrm{HasChain}_j(u) \land \neg\mathrm{HasChain}_{j+1}(u)`$ characterizing the von Neumann ordinal $`j_{\mathrm{vN}}`$ (using strictly increasing bound variable indices $`v_1, \dots, v_{j+1}`$ and distinct-variable `cM` atoms), and let $`\phi_j(v_0) \equiv \mathrm{gen\_delta0}(\mathrm{code}_j)`$ encode $`\forall u \in v_0.\,(\mathrm{Ord}_j(u) \to \Psi_h(u, v_0))`$ (so $`\mathrm{FV}(\phi_j) = \{v_0\}`$). Because `code_j` has $`O(j)`$ commands with `cmd = 4 + s` ($`s \le j + O(1)`$), the closure counter satisfies $`M_j = \Theta(j^2)`$, while $`\mathrm{code}_j \le 2^{2^{O(j)}}`$.
5. **Uniform Stage Admission Bound ($`k_j \le A(j)`$):** Consider the single fixed pure-`{→, ∀, ∉, ⊥}` sentence (with distinct-variable `cM` atoms):

```math
\Sigma_h \;\;:\equiv\;\; \mathrm{Ext} \;\to\; \forall u.\;\Big(\big(\mathrm{HF}^{**}(u) \land \mathrm{IsOrd}(u)\big) \;\to\; \neg\forall v_0.\,\big(\mathrm{HF}^{**}(v_0) \to (u \in v_0 \to \Psi_h(u, v_0))\big)\Big).
```

   Let $`(V, E) \models \mathrm{CGB2Ax} + \mathrm{Ext}_{\mathrm{FO}}`$ and suppose $`(V, E) \models \mathrm{HF}^{**}(u) \land \mathrm{IsOrd}(u)`$. By **Lemma 2(5)** (`HF**(u) => u ∈ H_V`), $`u = \iota(\tilde{u})`$ for a unique $`\tilde{u} \in \omega^{W_Q} = \omega^{L^{W_Q}}`$. Because $`L^{W_Q} \models \mathrm{ZFC}`$, $`L^{W_Q}`$ contains a witness $`\tilde{v}_0 = \{\tilde{u}, \langle \text{tableau}, \tilde{y} \rangle\} \in V_\omega^{W_Q}`$ satisfying $`\tilde{u} \in^{W_Q} \tilde{v}_0 \land \neg\Psi_h(\tilde{u}, \tilde{v}_0)`$. Setting $`v_0 = \iota(\tilde{v}_0) \in H_V`$, Lemma 2(3) and 2(4) give $`(V, E) \models \mathrm{HF}^{**}(v_0) \land u \in v_0 \land \neg\Psi_h(u, v_0)`$. Thus $`(V, E) \models \Sigma_h`$ in every model of `CGB2Ax + Ext`, so Gödel Completeness and Lemma 2.5(1) supply a **single fixed $`O(1)`$-length Hilbert proof** of $`\Sigma_h`$.

   For each standard $`j \in \mathbb{N}`$:
   - Derive $`\mathrm{Ext} \to \exists u.\,(\mathrm{HF}^{**}(u) \land \mathrm{IsOrd}(u) \land \mathrm{Ord}_j(u))`$ in $`O(j^2)`$ Hilbert steps (iterating `axG` successor and `HF**` closure $`j`$ times from $`\emptyset`$), and combine with $`\Sigma_h`$ to obtain $`\mathrm{Ext} \to \neg\forall v_0.\,(\mathrm{HF}^{**}(v_0) \to \phi_j^{\mathrm{raw}}(v_0))`$.
   - Strip the $`M_j = \Theta(j^2)`$ vacuous `Close_{M_j}` subset quantifiers $`\forall v_k \subseteq v_0`$ ($`k = 1, \dots, M_j`$). Since variables $`v_1, \dots, v_{j+1}`$ occur bound (never free) in $`\phi_j^{\mathrm{raw}}`$, each vacuous-quantifier step uses formula-level vacuous elimination (`gb2_vacQuant_form` over the $`O(j + k)`$-size matrix), costing $`O(j^2)`$ steps per quantifier and $`O(j^4)`$ Hilbert steps total.
   - Compile via `compile_cGB2Proof` and terminate with `MP(Theta_HF(phi_j))` per Lemma 0(2). Even under worst-case unmemoized binary tree expansion, the compiled list length satisfies $`L(j) \le 2^{O(j^4)}`$ (and $`O(j^4)`$ for linear-chain `MP` assembly), with intermediate formula codes bounded by $`2^{2^{O(j^2)}}`$. By Section 3.3, $`k_j = \mathrm{cPair}(p_j, \mathrm{code}_j) \le 2^{2^{2^{O(j^4)}}} \in \mathcal{E}^3`$. Since $`A(j)`$ dominates all elementary functions, there exists $`j_0 \in \mathbb{N}`$ such that $`k_j \le A(j)`$ for every $`j \ge j_0`$.
6. **Pointwise Dominance for All $`n \ge N_0 := A(j_0)`$:** Given $`n \ge A(j_0)`$, choose $`j \ge j_0`$ with $`A(j) \le n < A(j+1)`$. Since $`k_j \le A(j) \le n`$, `D(n)` visits $`k = k_j`$, verifies $`\mathrm{run\_proof\_word}(p_j) = \Theta_{\mathrm{HF}}(\phi_j)`$, and terminates `search_vh` at some $`m = \mathrm{cPair}(q, h)`$ with $`\mathrm{run\_proof\_word}(q) = \Theta_{V_{2h}}(\phi_j)`$. By Theorem 1(2) and `1-Con(ZFC)`, $`\exists x_0 \in V_{2h}`$ with $`V_\omega \models \neg\phi_j(x_0)`$, forcing $`2h > \mathrm{rank}(x_0) > h_{\mathrm{env}}(j) = 2(1 + \max_{i \le A(j+1)} f(i)) + 2`$. Hence

```math
D(n) \;\ge\; m + 1 \;>\; h \;>\; 1 + \max_{i \le A(j+1)} f(i) \;>\; f(n). \qquad \square
```

---

## 7. Verification Suite Summary and Reproducibility

All compiled binaries, reference semantics, symbolic AST checks, C99 lockstep traces, super-clock invariants, and SAT certificates are verified offline by `verify_zfc_diag.py`:

```bash
ulimit -v 2097152 && python3 -IB verify_zfc_diag.py   # EXIT 0 (~4.1s)
ulimit -v 2097152 && python3 -OIB verify_zfc_diag.py  # EXIT 1 (refuses -O)
```

| Suite | Scope Verified | Result |
|---|---|---|
| **Suite 1** | Structural reachability (`358/358`, `351/351`, `351/351`), `.tbl` $`\leftrightarrow`$ `.tm` bijection, canonical unique HALT (`---` / `1RZ`), `92/92` VM core transitions, `0` `homeGuard` violations, `100%` site audit (`10,965` / `10,897` / `10,898` sites) | PASS |
| **Suite 2** | `reference_zfc_diag.py` finite-model (`V_3`, `V_4`), `a == d2` fall-through (`[2, 1, 0, 7] -> 0`), `500/500` `FV <= {0}` checks, `12/12` `zf_173` sub-DAGs on literal integers, exact symbolic AST match on `build_ext`, `build_want_hf`, `build_want_vh(0..5)`, and `gen_delta0` (`86/86` codes) | PASS |
| **Suite 3** | Concrete integer-exact RM execution of `proof_runner` (`11` words + live `MP` match), `gen_delta0`, and tetration clock `step_sav` ($`T \mapsto f^T(0)`$ with `R_CLK` untouched) | PASS |
| **Suite 4** | Literal blank-tape-to-HALT C99 execution: `smoke_b1` (`351` states) halts in `83,715` TM steps (`R_N = 1`, `W_final = 201`, `0` debris), and `smoke_b2` (`351` states) halts in `150,837` TM steps (`R_N = 2`, `W_final = 254`, `0` debris) | PASS |
| **Suite 5** | Literal C99 lockstep injected theorem match (`h = s1 = 42` $`\to`$ `search_vh`, `R_N: 1->2`, `104,266` TM steps) and injected rank-witness match (`h = s1 = 77` $`\to`$ clean HALT, `R_N = 5`, `103,013` TM steps) on `smoke_b1` | PASS |
| **Suite 6** | `358`-state flagship: (6a) literal blank-tape boot to `(root=49, pc=0, W=28, [0]*14)` in `4,547` TM steps, (6b) `50,000,000`-step blank-tape C99 run ALIVE (`ones=6964, span=(-6983, 4)`), (6c) `6,000`-RM-step (`53,176,428` TM steps) C99 lockstep inside super-clock (`SAV=41, T=347`, `0` debris), and (6d) structural and concrete verification of the compiled tetration super-clock $`B' = h^{f^{44}(0)}(0)`$ | PASS |
| **Suite 7** | `358`-state flagship: (7a) blank-tape warm-up reaches `W = 75 > 74` at step `16,843` (`min_W_margin = +10`, `0` shrinks, `0` debris), (7b) injected match $`\to`$ `search_vh` and injected rank-witness $`\to`$ clean HALT at `(349, 0)` in C99 lockstep, and (7c) `zfc_diag_v2_sat_bundle.json` SHA-256, transition-table bijection, and `boot_spec` verification | PASS |

An independent black-box BFS decompilation directly from `zfc_diag.tbl` (zero imports from `build_zfc_diag.py` or `cdag_vm`) additionally confirmed all `8,345` reachable main sites, global $`W`$-monotonicity (`INC: +1`, `DEC_nz: +1`, `DEC_z: 0`, `JMP: 0`), unique HALT at `pc = 52`, and exact symbolic semantics of the decompiled super-clock `pc = 0..44`.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
