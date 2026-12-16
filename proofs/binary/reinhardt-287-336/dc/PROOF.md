# Soundness, Completeness, and Verification Proof: Binary Contextual-DAG Turing Machine for `Con(ZF(j) + DC + Reinhardt)` (`336` States)

maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

**Artifacts:**
- Compiled blank-tape binary TM (`3`-state Rado `BB(3)` self-booter): [reinhardt_dc_con.tm](reinhardt_dc_con.tm) (`336` states, canonical 1-line extended-TNF), [reinhardt_dc_con.tbl](reinhardt_dc_con.tbl) (verbatim multi-line table), and [reinhardt_dc_meta.json](reinhardt_dc_meta.json)
- Shared calculus, exact-`ZF171` Hilbert refutation compiler, and `-O`-hardened 8-suite verifier: [calculus_rdc_v8.py](../calculus_rdc_v8.py), [hilbert_smoke_compiler.py](../hilbert_smoke_compiler.py), and [verify_reinhardt.py](verify_reinhardt.py)

---

## 1. Summary and Mandatory Consistency-Strength Framing Caveat

We construct, minimize, and verify a standalone blank-tape-booting binary Contextual-DAG Turing machine (`reinhardt_dc_con.tm`) enumerating proofs in `ZF(j) + DC_chain + Reinhardt` (full two-sided `cA34J`, `Ext`, `Found`, 2-variable pure-$`\{\in\}`$ elementarity `PElem2^*`, `JNontriv`, and the 64-node pure-$`\{\in\}`$ `DC_chain` axiom).

> **Mandatory Framing Caveat (`Con(ZF(j) + DC + Reinhardt)` vs `Con(ZFC + I_0)`):**
> - By Bagaria, Koellner, and Woodin (2019, Theorem 2.2) and Goldberg (2020), $`\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt} \vdash \mathrm{Con}(\mathrm{ZFC} + I_0)`$, so assuming $`\mathrm{Con}(\mathrm{ZFC} + I_0)`$, `ZFC + I_0` cannot prove $`\neg\mathrm{Halt}(\texttt{reinhardt\_dc\_con.tm})`$.
> - However, `reinhardt_dc_con.tm` halts if and only if $`\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt}`$ is inconsistent. Therefore its non-halting is guaranteed only under the strictly stronger, currently open choiceless large-cardinal hypothesis $`\mathrm{Con}(\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt})`$, not under $`\mathrm{Con}(\mathrm{ZFC} + I_0)`$ alone. If $`\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt}`$ were refuted in $`\mathrm{ZF}`$, `reinhardt_dc_con.tm` would halt even if $`\mathrm{ZFC} + I_0`$ is consistent (unlike `I0-469` / `I0-451`, whose non-halting follows from $`\mathrm{Con}(\mathrm{ZFC} + I_0)`$ alone).
> - For an exact apples-to-apples consistency-strength comparison against the 325-state `Reinhardt` machine, see the sibling choiceless machine [reinhardt_nodc_con.tm](../nodc/reinhardt_nodc_con.tm) (`287` states).

| Metric | `reinhardt_dc_con.tm` (`336`st) | Prior `I0-469` / `I0-451` | Prior `Reinhardt 325` |
|---|---|---|---|
| **Exact Theory** | `ZF(j) + DC_chain + Reinhardt` | `ZFC + I_0` | `ZF(j) + Reinhardt` (choiceless) |
| **Total Blank-Tape States** | **336** (`36` core + `297` decoder + `3` `BB(3)` self-booter, `-133` vs `I0-469`) | 469 / 451 | 325 (`36` + `286` + `3`) |
| **Defined Transitions / HALT** | `671` defined, strictly `1` unique global HALT `(44, 0)` | - | - |
| **Reachability / Sites / Depth** | `336/336` (`100%`) / `8,362` sites (`100%` PASS) / `max_depth = 40` | - | - |
| **Blank-Tape `BB(3)` Boot** | `pc=12` at step `7,263` (`W=40`), clean `FETCH_CMD` `pc=21` (`np=2`, other regs `0`) at step `71,879` (`W=181 >> 40`, `min_W_margin=+18`, `0` debris) | - | - |
| **Grammar Minimization** | CaDiCaL SAT minimization proved `Q = 335` unsatisfiable in this grammar | - | - |
| **Verbatim `.tbl` SHA-256** | `09a86269493b24dc9adc971ee214b2705b398559c9b4a4fffb696d4b537e3bde` | - | - |
| **Canonical `.tm` SHA-256** | `efe9e84cbfe97dae3a00f35cb6e42ad89a1bdbd08d4de117b941ffb8635eb761` | - | - |

---

## 2. Exact `MUL6P6` Language, Gödel Coding, and 4-Command Proof Enumerator

Let $`\mathrm{tri}(n) = n(n+1)/2`$ and $`\mathrm{cPair}(x, y) = \mathrm{tri}(x + y) + y`$. Upgrading `ZF171`'s `dagNd_71` (`t += 4`) to `inc6 = node(inc4, inc2)` inside `dagNd_73` (`+1` internal DAG node) gives the bijective 6-tag formula coding (`MUL6P6`, all compound codes $`\ge 6`$, atoms `0..5`):

| Code / Constructor | Formula Semantics | Exact Arithmetic Definition |
|---|---|---|
| `0`, `1`, `2` (`cF`) | $`\top`$, HALT target (`SHIFT` halts iff $`t + h = 1`$), $`\bot`$ | `0`, `1`, `2` |
| `cI(a, b)`, `cQ(x, a)` | $`a \to b`$, $`\forall v_x.\, a`$ | $`6\cdot\mathrm{cPair}(b, a) + 6`$, $`6\cdot\mathrm{cPair}(x, a) + 7`$ |
| `cM(a, b)`, `cE(a, b)` | $`v_b \notin v_a`$, $`v_a \neq v_b`$ | $`6\cdot\mathrm{cPair}(b, a) + 8`$, $`6\cdot\mathrm{cPair}(b, a) + 9`$ |
| `cJ(a, b)`, `cP(a, b)` | $`J(v_a, v_b)`$, $`\mathrm{IsPureIn}(a)`$ | $`6\cdot\mathrm{cPair}(b, a) + 10`$, $`6\cdot\mathrm{cPair}(b, a) + 11`$ |

For all $`a, b \in \mathbb{N}`$, $`\max(a, b) \le \mathrm{cPair}(b, a) < 6\cdot\mathrm{cPair}(b, a) + 6`$, so every variable occurring in any compound code $`c \ge 6`$ satisfies $`v < c`$, and $`\mathrm{cQ}(x, a) \equiv 1 \pmod 6 \neq 0 \equiv \mathrm{cI}(b, c) \pmod 6`$ preserves `ZF171`'s `cWordPA`/`cWordLA` stack compiler verbatim.

### 2.2 4-Command Proof Enumerator Semantics

- `tag == 0` (**`SHIFT`**): If $`t + h = 1`$, HALT. Otherwise $`t' := h`$, $`h' := \mathrm{cFst}(w)`$, $`w' := \mathrm{cSnd}(w)`$.
- `tag == 1` (**`AX_ELEM_DC`**): Moves $`d \to a`$ (`d := 0, h := 1`), pushes $`\mathrm{PElem2}^*(a)`$ onto $`w`$, sets $`t' := \mathrm{DC}_{\mathrm{chain}}(0)`$, and clears $`a = d = h = 0`$.
- `tag == 2` (**`MP(x)`**): Unpairs $`x`$ from `pl`, sets $`d' := d + x`$, pushes `0` onto $`w`$ and sets $`t' := d'`$ if $`h = \mathrm{cI}(t, d')`$ (otherwise sets $`t' := 0`$), and clears $`h' := 0`$.
- `tag >= 3` (**`AX_MAIN(a, x, y)`**): With $`a = \mathrm{tag} - 3`$, $`u = d_{\mathrm{old}} \le d_2 = d_{\mathrm{old}} + x`$, $`h_2 = h_{\mathrm{old}} + y`$, pushes `[cAxA16, cAxA5', cAxA2, cAxA7(u<=d2), cQ(u, h_old), t_old]` onto $`w`$, sets $`t' := \mathrm{cAxG\_RDC}(a, d_2, h_2)`$ if $`a \neq d_2 \land a \neq h_2`$ (otherwise clears $`t' := 0`$ and falls through `mp_blk` if $`a = d_2`$), and clears $`a = d = h = 0`$.

---

## 3. Literal Decoded Axiom ASTs

```text
Unbundled logic axioms on stack w (exact ZF171):
  cAxA7(a,d,h,u)  = ((a -> u) -> d) -> ((d -> a) -> (h -> a))          [side condition u <= d]
  cAxA2(d,h)      = ~forall v_h.(v_d != v_h)
  cAxA5'(a,d,h)   = forall v_d.forall v_a.h -> forall v_a.forall v_d.h
  cAxA16(a,d,h)   = forall v_h.(~forall v_h.a -> d) -> (~forall v_h.d -> a)

Gated bundle cAxG_RDC(a, d, h) [a != d, a != h]:
  G[pmem    ] = Pure((v_h notin v_d))
  G[pimpall ] = Pure(d) -> ~(Pure(forall v_h.d) -> ~(Pure(h) -> Pure(d -> h)))
  G[a34j    ] = ((J(v_d, v_a) -> J(v_h, v_a)) -> ~(J(v_a, v_d) -> J(v_a, v_h))) -> (v_d != v_h)
  G[jfun    ] = J(v_a, v_d) -> J(v_a, v_h) -> ~(v_d != v_h)
  G[vmq     ] = (v_h notin v_d) -> forall v_a.(v_h notin v_d)
  G[vmj     ] = J(v_d, v_h) -> forall v_a.J(v_d, v_h)
  G[a34q    ] = (forall v_a.((v_h notin v_a) -> (v_d notin v_a)) -> ~forall v_a.((v_a notin v_h) -> (v_a notin v_d))) -> (v_d != v_h)
  G[ext     ] = forall v_a.((v_a notin v_h) -> (v_a notin v_d)) -> forall v_a.((v_a notin v_d) -> (v_a notin v_h)) -> ~(v_d != v_h)
  G[found   ] = forall v_h.(forall v_a.(~(v_a notin v_h) -> (v_a notin v_d)) -> (v_h notin v_d)) -> forall v_h.(v_h notin v_d)
  G[jtot    ] = ~forall v_a.~J(v_d, v_a)
  G[jnontriv] = ~forall v_a.forall v_d.(J(v_a, v_d) -> ~(v_a != v_d))
  CoreQ       = forall v_a.(HB(a, h) -> ~forall v_h.(HS(a, d, h) -> (v_h notin v_a)))   [exact G_B2(J) hull]

Dedicated AX_ELEM_DC (tag == 1, input formula code a = d_in):
  PElem2*(a)  = Pure(a) -> a_tilde -> J(v0, v_a) -> J(v1, v_{a+1})
                  -> forall v0.forall v1.(~a_tilde -> ~(v_a != v0) -> (v1 != v_{a+1}))
                where a_tilde = wrap_ge2(a) = forall v2.forall v3...forall v_a.forall v_{a+1}. a
  DC_chain(0) = forall v1.(
                  forall v2.((v2 notin v0) -> (v2 notin v1))                                   [C <= T]
                  -> forall v2.forall v3.(~(v3 <=_{v0} v2) -> ~(v2 <=_{v0} v3) -> ~(v3 notin v1) -> (v2 notin v1)) [Chain(C)]
                  -> forall v2.(forall v3.(~(v3 <=_{v0} v2) -> (v3 notin v1)) -> (v2 notin v1))         [NoMax(C)]
                  -> forall v2.(v2 notin v1)                                               [Empty(C)]
                ) -> forall v2.(forall v3.(~((v2 <=_{v1} v3) -> (v3 <=_{v1} v2)) -> (v3 notin v0)) -> (v2 notin v0)) [NoStrictMax(T)]
                  -> forall v2.(v2 notin v0)                                               [Empty(T)]
```

Every atomic `cM(p, q)` and `cJ(p, q)` across all axioms (including all 20 atomic occurrences in `DC_chain(0)`) is strictly off-diagonal ($`p \neq q`$).

---

## 4. Soundness, Completeness, and Consistency-Strength Proof

### Theorem 1 (Choice-Free Soundness in $`\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt}`$)

Let $`(V, \in, j) \models \mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt}`$. Interpret `cP(a, b)` as the closed syntactic predicate $`\mathrm{IsPureIn}(a)`$ (smallest subset of $`\mathbb{N}`$ containing $`\{\mathrm{cM}(x, y)\}`$ and closed under $`\mathrm{cI}, \mathrm{cQ}`$). Then every axiom emitted by `AX_MAIN` and `AX_ELEM_DC` holds under all assignments:
1. **Logic (`A7, A2, A5', A16`, `MP`, `GEN`) and `d == h` edge cases:** Verified across all 11 conjuncts (including `found` collapsing to consequent $`\forall v_d.\, v_d \notin v_d = \top`$, and `a34j`/`a34q` collapsing to $`\bot \to \bot = \top`$).
2. **Choice-Free `G_B2(J)` Witness Hull (`~cCoreQ`) via Scott's Trick:** For any $`\{\in, J\}`$-formula $`\psi(u, y)`$ and seed $`u_0 \in V`$, define by Foundation and Separation($`j`$):

```math
\mathrm{fiber}(u) := \{ y \in V_{\alpha(u)} : \psi(u, y) \}, \qquad \alpha(u) := \min \{ \alpha \in \mathrm{Ord} : \exists y \in V_\alpha.\, \psi(u, y) \}.
```

   Setting $`S_0 := \mathrm{fiber}(u_0)`$ and $`S_{n+1} := \bigcup_{z \in S_n} \bigcup_{u \subseteq z} \mathrm{fiber}(u)`$ ($`u \in \mathcal{P}(z)`$), Collection($`j`$) + Power Set + Union yield the hull $`C := \bigcup_{n < \omega} S_n \in V`$ satisfying $`\mathrm{HB}(C, u_0) \land \mathrm{HP}(C, d, h)`$ with zero `AC` and zero `DC`.
3. **2-Variable Pure-$`\{\in\}`$ Elementarity `PElem2^*(a)`:** Vacuously true for $`a < 6`$. For $`a \ge 6`$ with $`\mathrm{IsPureIn}(a)`$, every variable of $`a`$ is $`< a`$, so $`\tilde{a} = \mathrm{wrap\_ge2}(a)`$ binds all variables $`\ge 2`$ leaving $`\mathrm{FV}(\tilde{a}) \subseteq \{v_0, v_1\}`$ with $`\{v_0, v_1\} \cap \{v_a, v_{a+1}\} = \emptyset`$, directly validated by pure-$`\{\in\}`$ elementarity of $`j`$.
4. **64-Node Pure-$`\{\in\}`$ `DC_chain(0)`:** Given nonempty $`T \in V`$ with no $`\subsetneq`$-max, `DC` yields a strictly $`\subsetneq`$-increasing sequence $`x_0 \subsetneq x_1 \subsetneq \dots`$ in $`T`$ whose range $`C = \{x_n : n < \omega\} \subseteq T`$ is a nonempty $`\subseteq`$-chain with no $`\subseteq`$-maximum. $`\square`$

### Theorem 2 (Completeness via Chang's Marked Quotient $`\mathcal{W} = \mathrm{WFPart}(Q(\emptyset))`$)

*(Remark: Direct `Ext + Found + G_B2(J)` on the raw quotient $`N = M/{\sim}`$ does not directly imply Separation, Replacement, or Union on $`N`$, as refuted by the explicit transitive class countermodel $`W^* := \{x \subseteq W^* : \lvert x \rvert \le \aleph_0 \lor \exists z \in x.\, \lvert z \rvert \ge \aleph_0\}`$, which satisfies every axiom of `reinhardt_dc_con.tm` yet fails Separation on $`\{\omega\} \cup \{\{u\} : u \subseteq \omega \land \lvert u \rvert \ge \aleph_0\}`$. Passing to Chang's definable marked quotient $`\mathcal{W} := \mathrm{WFPart}(Q(e))`$ recovers full $`\mathrm{ZF}(\hat{j}) + \mathrm{DC} + \mathrm{Reinhardt}`$.)*

Let $`\mathcal{M} = (M, \sim, \in, J, P)`$ be any first-order model of the calculus.
1. **Equality Congruence and Raw Quotient $`N = M / {\sim}`$:** By `A34Q`, full two-sided `A34J`, `VMQ`, `VMJ`, and `Ext`, $`\sim`$ ($`\neg E`$) is a full two-sided congruence for $`\{\in, J\}`$. Passing to $`N = M / {\sim}`$ gives a standard structure $`(N, =, \in, J)`$ satisfying `Ext`, `Found`, `GateHull` (`G_B2(J)` for all $`\{\in, =, J\}`$-definable relations), `J-Tot`, `J-Fun`, `J-Nontriv`, `PElem2^*`, and `DC_chain`.
2. **Full $`k`$-Variable Pure-$`\{\in\}`$ Elementarity on $`N`$:**
   - Replace $`\bot`$ by $`\bot_{\mathrm{pure}} := \forall v_u.\forall v_v.\, (v_v \notin v_u)`$ (equivalent to $`\bot`$ on $`N`$ since `exists_isEmpty` + `exists_singleton` from `G_B2` give $`\emptyset \in \{\emptyset\}`$). By `P-Mem` + `P-ImpAll`, $`\vdash \mathrm{Pure}(\ulcorner\varphi^*\urcorner)`$ for every pure-$`\{\in\}`$ formula $`\varphi`$.
   - Using `alphaRename_nil`, `gb2_vacQuant_form`, and `gb2_cRM` to strip `wrap_ge2`, and `t_A34Qraw`, `t_Fwd_to_EqM`, and `Ext` to replace $`\neg\mathrm{cE}`$ by $`\mathrm{cEqM}`$ inside $`\forall v_0.\forall v_1`$, `PElem2^*` gives 2-variable pure-$`\{\in\}`$ elementarity on $`N`$.
   - From 2-variable elementarity, `Ext`, `exists_singleton`, and `exists_pair`: `J-Mem` ($`y \in x \leftrightarrow j(y) \in j(x)`$), `J-Inj` ($`j(x) = j(y) \to x = y`$), $`j(\{x\}) = \{j(x)\}`$, $`j(\{x, y\}) = \{j(x), j(y)\}`$, and $`j(\langle x, y\rangle) = \langle j(x), j(y)\rangle`$.
   - Applying 1-variable `PElem2^*` to $`\theta(p) \equiv \exists x_1\dots x_k.\,(p = \langle x_1, \langle \dots, x_k\rangle\rangle \land \psi(x_1,\dots,x_k))`$ gives full $`k`$-variable pure-$`\{\in\}`$ elementarity $`j : N \prec N`$.
3. **Full $`\mathrm{ZF}(\hat{j})`$ on $`\mathcal{W} := \mathrm{WFPart}(Q(e))`$:** Let $`e = \emptyset \in N`$. Because `cCoreQ(a, d, h)` provides `GateHull` for all $`\{\in, =, J\}`$-definable relations on $`N`$, `ZF171`'s `GateModel/Axioms.lean` (`Q.exists_sep`, `Q.exists_repl`) and `GateModel/WellFounded.lean` (`WFPart`) directly yield $`\mathcal{W} \models \mathrm{ZF}(\hat{j})`$, including full `Separation(j_hat)` and `Collection(j_hat)`.
4. **Pure-$`\{\in\}`$ Elementarity of $`\hat{j} : \mathcal{W} \prec \mathcal{W}`$:** Since $`e = \emptyset`$, markedness ($`e \in x`$), marked bisimulation `Eqv(e, x, y)`, and `WFPart(Q(e))` are pure-$`\{\in\}`$-definable without parameters, so $`j(e) = e`$ and $`k`$-variable pure-$`\{\in\}`$ elementarity of $`j`$ on $`N`$ descends to a pure-$`\{\in\}`$ elementary embedding $`\hat{j} : (\mathcal{W}, \in_Q) \prec (\mathcal{W}, \in_Q)`$.
5. **Nontriviality of $`\hat{j}`$ on $`\mathcal{W}`$:**
   - *$`\in`$-Induction Lemma on $`N`$:* For any $`\{\in, =, J\}`$-formula $`\Phi(x)`$, if $`\neg\Phi(y)`$, apply `GateHull` to $`R(u, v) :\equiv (u = e \land v = y) \lor (\mathrm{IsSingletonOf}(u, v) \land \neg\Phi(v))`$ started at $`(e, y)`$. Its hull $`C \in N`$ contains $`y`$, satisfies $`\forall z \in C.\, \neg\Phi(z)`$, and satisfies $`\forall z \in C.\forall w \in z.\, \neg\Phi(w) \to w \in C`$ (since $`\{w\} \subseteq z`$). Applying `Found` to $`C`$ gives an $`\in`$-minimal counterexample $`z_0 \in C`$.
   - By $`\in`$-induction on $`N`$ (via `collect`, `exists_transitive_superset`, and `select` on marked pairs), every $`x \in N`$ admits a unique marked copy $`\iota(x) \in \mathcal{W}`$ defined by a parameter-free pure-$`\{\in\}`$ formula $`\mathrm{Copy}(x, m)`$, yielding an injective $`\in`$-embedding $`\iota : N \hookrightarrow \mathcal{W}`$.
   - By pure-$`\{\in\}`$ elementarity of $`j`$ applied to $`\mathrm{Copy}(x, m)`$, $`\hat{j}(\iota(x)) = \iota(j(x))`$. Thus $`j(x) \neq x`$ (`J-Nontriv`) implies $`\hat{j}(\iota(x)) \neq \iota(x)`$.
6. **Full Set `DC` on $`\mathcal{W}`$ from `DC_chain` on $`N`$:**
   - Literal $`\omega \in N`$ exists via `GateHull` (seed $`(e, e)`$, step $`n \mapsto n \cup \{n\}`$).
   - For any finite function $`s = \{\langle k, x_k\rangle : k \le n\} \in N`$ and any $`y \in N`$, $`s \cup \{\langle n+1, y\rangle\} \in N`$ exists via `GateHull` on $`R_{\mathrm{add}}(u, v) :\equiv (u = e \land v = \langle n+1, y\rangle) \lor (\exists k \le n.\, u = \{\{k+1\}\} \land v \in s \land \mathrm{fst}(v) = k)`$ (since $`\{\{k+1\}\} \subseteq \langle k+1, x_{k+1}\rangle`$).
   - Given nonempty $`A^* = [a] \in \mathcal{W}`$ and serial $`R^* = [r] \subseteq A^* \times A^*`$, pick any marked $`x_0 \in a`$ and apply `GateHull` to $`R_{\mathrm{tree}}(u, v)`$ (seed $`(e, \{\langle 0, x_0\rangle\})`$, step $`s \mapsto s \cup \{\langle n+1, y\rangle\}`$ for marked $`y \in a`$ with $`[s(n)] R^* [y]`$). Its hull $`T \in N`$ is nonempty and satisfies `NoStrictMax(T)` literally in $`N`$ (via `IsHull.cover` at $`u = s \subseteq s`$).
   - Applying `DC_chain(T)` in $`N`$ produces a nonempty $`\subseteq`$-chain $`C \subseteq T`$ with `NoMax(C)`. Finally, Replacement in $`\mathcal{W}`$ applies to arbitrary $`N`$-definable relations with parameters from $`N`$ (including $`C \in N`$, supported directly by `CoreQ(J)` via the 2-step unmarked wrapper $`C_1 = \{a\} \cup \{\{x\} : x \in a\}`$), so applying Replacement to the $`N`$-definable functional relation $`F(k, x) :\equiv \exists s \in C.\, \langle k, x\rangle \in s`$ yields $`f^* : \omega_Q \to A^*`$ in $`\mathcal{W}`$ with $`\forall n \in \omega_Q.\, (f^*(n), f^*(n+1)) \in R^*`$.

Hence $`(\mathcal{W}, \in_Q, \hat{j}) \models \mathrm{ZF}(\hat{j}) + \mathrm{DC} + \mathrm{Reinhardt}`$. $`\square`$

### Theorem 3 (Consistency Strength and Independence)

By Theorems 1 and 2 and `ZF171`'s `cWordPA`/`cWordLA` proof-word compiler (constructively verified in [hilbert_smoke_compiler.py](../hilbert_smoke_compiler.py) including live `Pure + PElem2*`, live `JNontriv`, and live `DC_chain` refutations):

```math
\neg\mathrm{Halt}(\texttt{reinhardt\_dc\_con.tm}) \;\Longleftrightarrow\; \mathrm{Con}\bigl(\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt}\bigr).
```

Since $`\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt} \vdash \mathrm{Con}(\mathrm{ZFC} + I_0)`$ (Bagaria, Koellner, and Woodin 2019, Thm. 2.2, Goldberg 2020), $`\mathrm{ZFC} + I_0 \nvdash \neg\mathrm{Halt}(\texttt{reinhardt\_dc\_con.tm})`$ (assuming $`\mathrm{Con}(\mathrm{ZFC} + I_0)`$), while $`\neg\mathrm{Halt}(\texttt{reinhardt\_dc\_con.tm})`$ holds under $`\mathrm{Con}(\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt})`$. $`\square`$

---

## 5. State Counts and 8-Suite Verification Certificates

Run the standalone `-O`-hardened 8-suite verifier via `ulimit -v 2097152 && python3 -IB verify_reinhardt.py` (`EXIT 0`, while `python3 -OIB verify_reinhardt.py` exits `1` with `RuntimeError`):

- **Suite 1 (Static, `.tbl`/`.tm` Bijection, Reachability, Core HW):** `336` blank-tape states (`36` core + `297` decoder + `3` `BB(3)` boot), `671` defined transitions, `336/336` reachable from state `0`, strictly `1` unique global HALT `(44, 0)`, `72/72` core HW exact, `0` static `homeGuard` violations, exact `.tbl == .tm` transition equality.
- **Suite 2 (Symbolic Bytecode and Finite-Model Audits):** Exact symbolic bytecode match for `ax_main` (all 11 `G_i` + `CoreQ`) and `ax_elem_dc` (`chain` and `trans`), `V_3` validity, all 5 adversarial countermodels rejected, exhaustive `16/16` `V_4` check for `DC_chain` and `DC_trans`.
- **Suite 3 (Guarded Concrete RM Suite, `s1 == s2 == 0`):** `SHIFT`, `MP`, guarded `tag=1` (`cP(1,0)=23` at `w=0`, `cQ(2,1)=49` at `w=276`), guarded `tag=3` (`cQ(0,0)=7` at `w=0`, `cI(0,0)=6` at `w=28`), and `wrap_ge2(0,1,2)` all pass.
- **Suite 4 (Exhaustive Pure-Python Site Audit):** `8,362/8,362` (`100%`) sites PASS (`max_fwd = 112`, `max_ret = 119`).
- **Suite 5 (Literal Blank-Tape C99 Lockstep):** Blank tape state `0` through `BB(3)` boot (`7,263` steps) plus `10,000` live RM steps equals `149,080,481` literal blank-tape C99 TM steps (`halted=0`, `0` tape debris).
- **Suite 6 (Unmodified Literal C99 Positive-Halt Probes):** `[MP(1), SHIFT]` halts in `654` RM / `539,517` TM steps (`final_pc=10`), and `SHIFT(1, 0)` halts in `20` RM / `2,789` TM steps (`final_pc=10`), `0` debris.
- **Suite 7 (Exact-`ZF171` Hilbert Refutation Compiler):** Test 1 (`T + bot -> HALT`, `19,026` commands), Test 2 (`T + (j=id)` vs live `cJNontriv -> HALT`, `381,412` commands), Test 3 (`T + ~DC_chain` vs live `tag=1 -> HALT`, `19,071` commands), and Test 4 (live `Pure` + live `PElem2*` at `tag=1 -> HALT`, `1,605,508` commands).
- **Suite 8 (Blank-Tape `BB(3)` Warm-Up Window Safety):** Verifies monotonic window growth from `pc=12` (`step=7,263`, `W=40`) to clean `FETCH_CMD` `pc=21` (`step=71,879`, `W=181 >> 40`, `min_W_margin=+18`, `0` shrinks, `0` debris).

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
