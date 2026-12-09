# Audit Walkthrough: Pure BLC `BBλ(ZFC)` Diagonalizer (`2,340` Bits `FixedE` / `2,510` Bits `PureProof`)

*maxilism · CC BY 4.0*

**Attribution:** Direct $`\Delta_0`$-over-`HF` minimum-witness extraction, the `BBλ(ZFC)` problem framing, and the Binary Lambda Calculus (BLC) wire format and pinned `Lambda.lhs` single-binder grammar are due to **John Tromp**.

This document separates the `BBλ(ZFC)` release family into three auditable layers: mathematical specification (`.textbook.lam`), pure-$`\beta`$ compression (`.textbook.lam` $`\leftrightarrow`$ `.blc`), and bit-for-bit encoding (`.lam` $`\to`$ `.blc`) with adversarial verification criteria.

---

## Release Manifest

Assuming arithmetic 1-consistency of `ZFC`, every deliverable normalizes under pure $`\beta`$-reduction to a canonical Scott numeral $`S_N`$ (bit length $`9N + 6`$) computing $`D_{\mathrm{ZFC}}^{2^{65536}}(0)`$, whose single step dominates every `ZFC`-provably-total unary function.

| Deliverable | Engine and Axiom Schema | Opaque Basis | Bits | Nodes | `.lam` Lines | `.textbook.lam` | On-Disk SHA-256 (`.blc`) |
|---|---|---|---:|---:|---:|---:|---|
| `zfc-fixede-hull0-2340.blc` | `FixedE` + Unified-`G` + Dual-`E` `Hull_0` + Shared-`pow` $`V_\omega`$ | `[M, C2]` (+ std-`Y`) | **2,340** | 845 | 227 | 3,680b (808n) | `f39910bab3107486dd4ae9b0e91c41ed3ac387db3eb2b8a57a0389884bce7543` |
| `zfc-fixede-hull0-yopq-2382.blc` | `FixedE` + Unified-`G` + Dual-`E` `Hull_0` + Shared-`pow` $`V_\omega`$ | `[Y, C2]` intact | **2,382** | 845 | 226 | 3,673b (805n) | `b12818c1dd3aacb04ccdb99ac89b55ab55468f83bc6a229705ba9675b4546bd2` |
| `zfc-pureproof-hull0-2510.blc` | `PureProof` (`eqN`, zero `pow_fn`) + Unified-`G` + Dual-`E` `Hull_0` | `[M, C2]` (+ std-`Y`) | **2,510** | 898 | 230 | 3,823b (854n) | `98268384f0e9d0a6e1cd33a06152ba1b46b859674e25c0ebe99cab4cd7762bfb` |
| `zfc-pureproof-zf1-2556.blc` | `PureProof` (`eqN`, zero `pow_fn`) + Unified-`G` + Dual-`E` `ZF-1` | `[M, C2]` (+ std-`Y`) | **2,556** | 917 | 237 | 3,913b (867n) | `bfb8d2aac4dc8280537deb331712b2fb12c4913359598d45f641e38499abb930` |

---

## Layer 1: Mathematical Specification (`.textbook.lam`)

### 1.1 Diagonalizer Semantics and Clock $`C_{2^{65536}}`$

The outer clock `two (two two) two two` normalizes by Church exponentiation ($`C_a\, C_b \equiv_\beta C_{b^a}`$) to exact $`C_{2^{65536}}`$: `two (two two) == C_16`, so `C_16 two == C_{65536}`, and `C_{65536} two == C_{2^{65536}}`. It iterates the worker $`w`$ starting from Scott $`0 = F`$:
- Given Scott input $`n`$, `go` advances the stage parameters $`(G, \mathrm{gn}, \mathrm{fl})`$ $`n`$ times from $`(F, F, \mathrm{two})`$, yielding formula list $`G_n`$, variable list $`\mathrm{gn}_n = [0, \dots, n-1]`$, and fuel $`F_n`$ ($`F_0 = 2`$, $`F_{k+1} = F_k^{F_k}`$).
- Starting with accumulator $`\mathrm{ac} = n + 1`$, the worker folds over every $`\phi \in G_n`$. For each $`\phi`$, it tests whether the stage-$`n`$ cut-free CPS tableau refutes:

```math
\Gamma_n \;\cup\; \big\{\forall x.\, \mathrm{HF}^{**}(x) \to \phi(x, c_0)\big\},
```

where $`\Gamma_n`$ is the finite set of closed `Hull_0` (or `ZF-1`) instances over $`G_n`$, and:

```math
\mathrm{HF}^{**}(x) \;:\equiv\; \forall U.\; \Big(\forall c.\, \forall b \in U.\, (\forall w \in c.\, w \subseteq b) \to c \in U\Big) \;\to\; \big(U \neq \emptyset \to x \in U\big).
```

- Whenever the tableau returns `T` (refuted), `search phi ac` enumerates stages $`V_1, V_2, \dots`$ of $`V_\omega`$ in Ackermann binary-mask order, evaluating $`\phi(t, \emptyset)`$ directly over $`V_\omega`$ until it finds a falsifying witness $`t^* \in V_{d^*+1}`$ ($`V_\omega \models \neg\phi(t^*, \emptyset)`$), adding $`d^*`$ to `ac` (`sr (sz two) (sc ac)`).

**Termination under arithmetic `1-Con(ZFC)`:** Every $`\phi \in G_n`$ is syntactically $`\Delta_0`$ with all free variables $`j \ge 1`$ bound to the fresh constant $`c_0 = 0`$ in the tableau (absent from all closed axioms $`\Gamma_n`$) and to $`\mathrm{emp} = \emptyset \in V_\omega`$ in `search`. If the tableau closes, soundness of `Hull_0` / `ZF-1` in `ZFC`, generalization on $`c_0`$, and instantiation $`c_0 := \emptyset`$ yield $`\mathrm{ZFC} \vdash \exists x \in V_\omega.\, \neg\phi(x, \emptyset)`$. By `1-Con(ZFC)` and $`\Delta_0`$-absoluteness of $`V_\omega`$, a witness $`t^* \in V_\omega`$ exists, so `search` terminates at minimum rank $`d^*`$ and outputs canonical Scott $`S_{\mathrm{ac} + d^*}`$.

### 1.2 Literal `HF**` Completeness in Pure `Hull_0` (Zero Extensionality, Zero Choice)

**Theorem 1.** For every pure-$`\in`$ $`\Delta_0`$ formula $`\phi(x)`$ with $`\mathrm{FV}(\phi) \subseteq \{x\}`$:

```math
\mathrm{ZFC} \vdash \exists x \in V_\omega.\, \neg\phi(x) \iff \mathrm{Hull}_0 \vdash \neg\forall x.\, (\mathrm{HF}^{**}(x) \to \phi(x)).
```

*Proof sketch.* The reverse direction follows from $`\mathrm{ZFC} \vdash \mathrm{Hull}_0`$ and $`\mathrm{ZFC} \vdash \forall x.\, (\mathrm{HF}^{**}(x) \leftrightarrow x \in V_\omega)`$. For the forward direction, let $`M \models \mathrm{Hull}_0`$, form the Leibniz quotient $`\overline{M} = M/(=_L)`$ (which satisfies FOL with equality `=` and all $`\{\in, =\}`$-instances of `Hull_0`, without Extensionality), and construct its internal non-extensional `S`-set structure $`(\overline{M}, \in_S)`$ and internal constructible universe $`L^{\mathrm{WF}} \models \mathrm{ZFC}`$. Because `S`-Separation and `S`-Power Set hold for **every** $`\{\in, =\}`$-formula of $`\overline{M}`$ (including formulas mentioning raw $`\in_{\mathrm{raw}}`$), $`\omega_S`$ supports full internal induction for raw-$`\in`$ predicates, covering all nonstandard $`k \in \omega_S`$.

1. **1-Step Finite-Set Chain Lemma in Pure `Hull_0`:** Given any `S`-function $`c : \{1, \dots, m\} \to \overline{M}`$ ($`m \in \omega_S`$, possibly nonstandard) with pairwise $`\neq_L`$-distinct values, let $`F = \{\langle c_i, c_{i+1} \rangle_S : 1 \le i < m\}`$ (using `=_L`-injective Kuratowski `S`-pairs) and pick $`d = \{z \in_S \operatorname{ran}(c) : z \notin_S z\}`$ (Russell's diagonal satisfies $`d \neq_L c_i`$ for all $`i`$). Applying `Hull_0` with seed $`d`$ and

```math
\psi(v, p) \;:\equiv\; (p =_L d \land v =_L c_1) \;\lor\; \exists q \in_S F.\, \mathrm{IsPair}_S(q, p, v)
```

   forces $`c_1 \in_{\mathrm{raw}} w`$ by `hb(w, d)`, inductively forces $`c_{i+1} \in_{\mathrm{raw}} w`$ for all $`i < m`$ via reflexivity $`c_i \subseteq c_i`$ and internal $`\omega_S`$-induction, and restricts every $`u \in_{\mathrm{raw}} w`$ to $`\{c_1, \dots, c_m\}`$ by Support (even if $`d`$ or some $`c_j`$ is a subset of another $`c_i`$). Thus every finite `S`-sequence of pairwise $`\neq_L`$-distinct elements exists as an exact raw set $`w \in \overline{M}`$.
2. **Internal $`\omega_S`$-Induction for Raw Transitive Realization $`(v_k, \iota_k)`$:** Represent $`V_k^{L^{\mathrm{WF}}}`$ via its canonical Ackermann coding $`A_k = \{0, \dots, t(k) - 1\} \subset \omega_S`$. Let $`P(k)`$ assert the existence of a transitive raw set $`v_k \in \overline{M}`$ and an $`\in`$-isomorphism $`\iota_k : (A_k, \in_{\mathrm{Ack}}) \xrightarrow{\sim} (\{z : z \in_{\mathrm{raw}} v_k\}, \in_{\mathrm{raw}})`$ such that every nonempty $`\mathrm{HF}`$-closed $`U`$ satisfies $`v_k \in_{\mathrm{raw}} U \land \forall z \in_{\mathrm{raw}} v_k.\, z \in_{\mathrm{raw}} U`$.
   - Base $`k = 0`$: take any raw empty set $`v_0`$ ($`\psi \equiv \bot`$). For any nonempty $`\mathrm{HF}`$-closed $`U`$ ($`b_0 \in U`$), $`\forall w \in v_0.\, w \subseteq b_0`$ holds vacuously, so $`v_0 \in U`$.
   - Step $`k \to k+1`$: Given $`(v_k, \iota_k)`$, set $`\iota_{k+1} \upharpoonright A_k := \iota_k`$ identically so previously realized elements in $`v_k`$ are preserved verbatim, and build the rest of $`\iota_{k+1}`$ by inner finite $`\omega_S`$-induction over the new codes $`j \in A_{k+1} \setminus A_k`$ (applying `S`-Separation to $`\approx`$-invariant raw-$`\in`$ predicates over a representative of $`\omega^N`$), extending a finite `S`-function one `S`-pair at a time using the 1-Step Chain Lemma to realize each new subset of $`v_k`$ (**zero Choice**). Distinct Ackermann codes differ in raw elements, so by `=_L`-congruence their raw realizations are pairwise $`\neq_L`$-distinct. Applying the 1-Step Chain Lemma to the image of $`\iota_{k+1}`$ builds transitive $`v_{k+1}`$ extending $`v_k`$. Every member of every $`w \in_{\mathrm{raw}} v_{k+1}`$ lies in $`v_k`$, so $`\mathrm{HF}`$-closure applied to $`b = v_k \in U`$ places every $`w \in U`$ and $`v_{k+1} \in U`$.
3. **$`\Delta_0`$ Transfer:** Transitivity of $`v_k`$ and `=_L`-congruence give $`M \models \phi(\iota_k(a)) \iff L^{\mathrm{WF}} \models \phi(a)`$ for every $`a \in A_k`$ and $`\Delta_0`$ $`\phi(x)`$. Hence a witness in $`V_\omega^{L^{\mathrm{WF}}}`$ transfers to a witness satisfying $`\mathrm{HF}^{**}(x) \land \neg\phi(x)`$ in $`M`$. $`\square`$

### 1.3 Uniform Ackermann-Interval Dominance

Let $`f`$ be any `ZFC`-provably-total unary function, and define $`h(j) := 1 + \max_{i \le A(j+1)} f(i)`$ using the Ackermann function $`A`$. By Theorem 1, `Hull_0` proves totality of $`h`$ using a fixed finite subset $`\Gamma_h \subset \mathrm{Hull}_0`$ and fixed cut-rank $`r_h`$. For each $`j`$, the bounded ordinal formula $`\mathrm{Ord}_j(u)`$ has size $`O(j)`$, and the implication $`\mathrm{Represents}(u, \underline{j}) \vdash \mathrm{Ord}_j(u)`$ is derived bottom-up by cutting only on the fixed-rank `Represents` step lemma (keeping cut-rank bounded by a constant $`r_1`$ independent of $`j`$). Cut-elimination yields a cut-free tableau height $`\le 2_{r_1}(O(j))`$, which `fl_n` (a tower of height $`n + 1`$) overtakes at stage $`O(\log^* j) + O(1)`$, while the query formula $`\theta_j`$ enters $`G_n`$ at stage $`O(j)`$ and $`\Gamma_h`$ enters at stage $`O(1)`$. Hence the admission stage $`p_h(j)`$ is primitive recursive in $`j`$, so $`p_h(j) \le A(j)`$ for all $`j \ge j_0`$. By monotonicity of `worker` ($`G_n \subseteq G_{n+1}`$ and $`F_{n+1} - (n+1) > F_n - n`$), for every $`n \ge A(j_0)`$, choosing $`j`$ with $`A(j) \le n < A(j+1)`$ yields $`\mathrm{worker}(n) \ge h(j) > f(n)`$.

### 1.4 `FixedE` (`2,340b` / `2,382b`) vs `PureProof` (`2,510b` / `2,556b`) and `M_D` Bounds

In `FixedE` ($`M_D = F_D^{F_D^{F_D}}`$), decoded `All`-counts across `G_D` give $`B_2 = 11`$, $`B_3 = 17`$, $`B_4 = 23`$ (strictly below the conservative upper bounds $`13, 19, 25`$). At $`D = 0, 1`$, $`\lvert G_D \rvert = 0`$ so zero queries execute ($`n_{\max} = 1 < 16 = M_0`$). At $`D = 2`$ ($`\lvert G_2 \rvert = 1, F_2 = 256, U_0 = 2`$), $`\log_2^2 n_{\max} \le 258.20 \ll 2051.0 = \log_2^2 M_2`$, and for all $`D \ge 3`$, $`2 \cdot 2^{F_D} \ll F_D^{F_D}`$, keeping every branch (including off-path `Nand-L` branches) strictly in bounds.

The `PureProof` companions (`2,510b` `Hull_0`, `2,556b` `ZF-1`) replace `pow_fn` with explicit `eqN` + literal-list `pq` closure, removing the $`M_D`$ tower altogether and allowing direct zero-patch evaluation `worker(0) = S_1` (`15b`) and `worker(1) = S_2` (`24b`).

---

## Layer 2: Compression and Machine-Checked Pure-$`\beta`$ Equivalence

Relative to the prior `3,213`-bit `BBλ(ZFC)` release (`zfc-3213.blc`, `1,009` nodes), the `-873`-bit reduction (`-27.2%`) to `2,340` bits (`845` nodes) comes from three architectural unifications plus pure-$`\beta`$ optimization:

1. **Unified Polymorphic Formula Generator `G`:** Replaces separate FOL (`gf`) and $`\Delta_0`$ (`gd`) generators with a single HOAS stream `\I.\Nd.\B.\e.` (`|G_0..4| = [0, 0, 1, 7, 79]`):
   - Axiom instantiation passes `ax E Nand (\u. All)`. Under normal-order $`\beta`$-reduction, `\u. All` discards the bounding term `(e i)`, generating all pure-$`\in`$ FOL formulas.
   - Query instantiation passes `phi E Nand BA` (tableau) and `phi InV NdV BQV` ($`V_\omega`$ search). Evaluating `B (e i) (\v. ...)` evaluates `(e i)` in the outer environment `e`, syntactically forbidding self-bounding $`\forall v \in v`$ without runtime guards.
2. **Shared-`pow` Ackermann-$`V_\omega`$ Engine:** The single combinator `pow = \k.\xs. k (\r.\c. r (\f. xs (\x. c (\i. i f x)))) (\c. c (\i. F))` (with `r` outer and `xs` inner) drives both `FixedE`'s `pM = pow (fl fl fl)` and `search`'s $`V_\omega`$ enumeration `cur_d = index (pow sz_d [F, T])` (`sz_0 = F = 0`, `sz_{d+1} = sz_d two`). Representing each $`t \in V_{d+1}`$ as the pair `\b. b i m` (Ackermann index `i` and bitmask `m`) yields:
   - `InV = \u.\z. u F (z T)` (`23b`, dual-oriented $`z \in u`$, zero `eq`, zero `{L, N}`, zero `Y`),
   - `emp = cur T F` (`13b`, head element `(0, \i. F)` $`= \emptyset`$).
3. **Dual-`E` Alignment and Pure-$`\beta`$ Compression:** Dual-`E` aligns `Hull_0`, `HF**`, `InV`, and `G` with zero argument swaps. Let-hoisting, argument permutation, continuation-passing, and shared subterm factoring reduce `.textbook.lam` (`3,680b` $`\to`$ `2,340b` on `zfc-fixede-hull0-2340`, `-1,340b`).

**Machine-checked pure-$`\beta`$ verification (`eta = False`):** All four deliverables match their `.textbook.lam` under open NbE (`[M, C2]`-opaque plus standard-`Y` cross-check for `2,340b`, `2,510b`, `2,556b`, and `[Y, C2]`-opaque for `2,382b`).

---

## Layer 3: Bit-for-Bit Encoding (`.lam` $`\to`$ `.blc`) and Independent Audit Checklist

### 3.1 Encoding Invariants

- All four `.blc` files are closed, prefix-free, pure ASCII `{0,1}` with **zero trailing newline** (`wc -c` equals exact bit length, and raw on-disk `sha256sum` matches the manifest).
- All four `.lam` files are multi-line (`226` to `237` lines), strict single-binder syntax (`\a.\b.`), compiling bit-for-bit to `.blc` with **zero hidden $`\beta`$-steps**.

### 3.2 One-Command Audit Instructions

Run the full 6-gate package verifier from the parent directory (`coc-1193-zfc-1385-2340-milestones/`, Python 3.10+, standard library only):

```sh
ulimit -v 2097152 && python3 -IB ../verify_all.py
```

Or run a quick standalone check on this directory using `../blc_tools.py`:

```sh
ulimit -v 2097152 && PYTHONPATH=.. python3 -B -c '
import hashlib, pathlib
from blc_tools import compile_pinned_ait, parse_bits, normal, check_beta_equiv_open
M = compile_pinned_ait(r"\x. x x")[0]
Y = compile_pinned_ait(r"\f. (\x. x x) (\x. f (x x))")[0]
C2 = compile_pinned_ait(r"\f.\x. f (f x)")[0]
for s, b, h, opq in [
    ("zfc-fixede-hull0-2340", 2340, "f39910bab3107486dd4ae9b0e91c41ed3ac387db3eb2b8a57a0389884bce7543", [M, C2]),
    ("zfc-fixede-hull0-yopq-2382", 2382, "b12818c1dd3aacb04ccdb99ac89b55ab55468f83bc6a229705ba9675b4546bd2", [Y, C2]),
    ("zfc-pureproof-hull0-2510", 2510, "98268384f0e9d0a6e1cd33a06152ba1b46b859674e25c0ebe99cab4cd7762bfb", [M, C2]),
    ("zfc-pureproof-zf1-2556", 2556, "bfb8d2aac4dc8280537deb331712b2fb12c4913359598d45f641e38499abb930", [M, C2]),
]:
    raw = pathlib.Path(f"{s}.blc").read_bytes()
    assert len(raw) == b and hashlib.sha256(raw).hexdigest() == h
    blc = parse_bits(raw.decode("ascii"))
    _, lam_bits = compile_pinned_ait(pathlib.Path(f"{s}.lam").read_text("ascii"))
    assert lam_bits == raw.decode("ascii")
    tb_src = pathlib.Path(f"{s}.textbook.lam").read_text("ascii")
    tb, _ = compile_pinned_ait(tb_src)
    assert check_beta_equiv_open(tb, blc, opq)
    if opq[0] == M:
        tb_y, _ = compile_pinned_ait(tb_src.replace("let M = \\x. x x in\nlet Y = \\f. M (\\x. f (x x)) in\n", "let Y = \\f. (\\x. x x) (\\x. f (x x)) in\n", 1))
        assert check_beta_equiv_open(tb_y, blc, opq)
assert normal(compile_pinned_ait(r"let two = \f.\x. f (f x) in two (two two)")[0]) == compile_pinned_ait(r"\f.\x. " + "f ("*16 + "x" + ")"*16)[0]
print("ALL BB-ZFC CORE CHECKS PASSED")
'
```

### 3.3 Primary Attack Surfaces for Independent Auditors

| Attack Surface | Concrete Failure Mode to Test | Exact Verification Criterion |
|---|---|---|
| Pure `Hull_0` $`\vdash \mathrm{HF}^{**}`$ completeness without Ext/Choice | Non-extensional duplicates (multiple empty sets/singletons) or nonstandard $`k \in \omega_S`$ breaking raw realization $`(v_k, \iota_k)`$ | Verify `S`-Separation holds for raw-$`\in`$ formulas (giving full $`\omega_S`$-induction), verify Kuratowski `S`-pair injectivity up to `=_L`, verify Russell's diagonal $`d \neq_L c_i`$ in the 1-Step Chain Lemma even when $`d \subseteq c_i`$ (e.g., $`d = \emptyset`$), and verify `iota_{k+1}` uses finite inner $`\omega_S`$-induction with zero Choice. |
| Shared-`pow` Ackermann-$`V_\omega`$ faithfulness | Wrong `r`/`xs` order breaking canonical prefix stability, inverted `InV` orientation, or wrong `emp` | Evaluate extracted `cur` at $`V_4`$ (`16` sets) and confirm `InV(i, j) == ((i >> j) & 1)` on all `256/256` pairs. Verify `search` returns exact minimum ranks `d* = 0..3`, `emp = ∅`, and dual orientation (`e 1 = e 2 = emp`). |
| Unified-`G` $`\Delta_0`$ and `e0` isolation | Self-bounding quantifier $`\forall v \in v`$ or free-variable access into dummy `e0 = gn` | Symbolically decode all `87` formulas in `G_0..4` (`0, 0, 1, 7, 79`). Verify 0 self-bounding quantifiers, free variables $`\subseteq \{x, c_0\}`$, and 0 accesses to a `POISON` sentinel placed at `e0`. |
| Uniform Ackermann-interval dominance | Hidden quantifier swap or growing cut-rank $`r(j)`$ in specializing `Hull_0` totality to $`\mathrm{Ord}_j`$ | Verify bottom-up derivation of $`\mathrm{Represents}(u, \underline{j}) \vdash \mathrm{Ord}_j(u)`$ cuts only on fixed-rank `Represents` (constant cut-rank $`r_1`$, cut-free height $`\le 2_{r_1}(O(j)) \ll F_n`$), and monotonicity of `worker(n)`. |
| `PureProof` live execution and `FixedE` off-path `M_D` | Deadlock/wrong stage count on `PureProof`, or off-path `Nand-L` overflow past $`M_D`$ in `FixedE` | Execute unmodified `PureProof` worker on Scott `0` and `1` $`\to`$ exact `S_1` and `S_2`. Verify `FixedE` decoded `B_2 = 11` gives $`\log_2^2 n_{\max} \le 258.20 \ll 2051.0 = \log_2^2 M_2`$ across all branches. |
