# Soundness, Completeness, and Verification Proof: Binary Contextual-DAG Turing Machine for Choiceless `Con(ZF(j) + Reinhardt)` (`287` States)

maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

**Artifacts:**
- Compiled blank-tape binary TM (`3`-state Rado `BB(3)` self-booter): [reinhardt_nodc_con.tm](reinhardt_nodc_con.tm) (`287` states, canonical 1-line extended-TNF), [reinhardt_nodc_con.tbl](reinhardt_nodc_con.tbl) (verbatim multi-line table), and [reinhardt_nodc_meta.json](reinhardt_nodc_meta.json)
- Shared calculus, exact-`ZF171` Hilbert refutation compiler, and `-O`-hardened 8-suite verifier: [calculus_rdc_v8.py](../calculus_rdc_v8.py), [hilbert_smoke_compiler.py](../hilbert_smoke_compiler.py), and [verify_reinhardt.py](verify_reinhardt.py)

---

## 1. Summary and Comparison vs 325-State Reinhardt

We construct, minimize, and verify a standalone blank-tape-booting binary Contextual-DAG Turing machine (`reinhardt_nodc_con.tm`) enumerating proofs in choiceless `ZF(j) + Reinhardt` (full two-sided `cA34J`, `Ext`, `Found`, `P-Mem`, `P-Imp`, `P-All`, 2-variable pure-$`\{\in\}`$ elementarity `PElem2^*`, `JNontriv`, and `G_B2(J)` `CoreQ`). Unlike the stronger `+ DC` sibling machine [reinhardt_dc_con.tm](../dc/reinhardt_dc_con.tm), `reinhardt_nodc_con.tm` has the exact same consistency strength as the 325-state `Reinhardt` machine:

```math
\neg\mathrm{Halt}(\texttt{reinhardt\_nodc\_con.tm}) \;\Longleftrightarrow\; \mathrm{Con}\bigl(\mathrm{ZF}(j) + \mathrm{Reinhardt}\bigr).
```

| Metric | `reinhardt_nodc_con.tm` (`287`st) | Prior `Reinhardt 325` | Delta |
|---|---|---|---|
| **Exact Theory** | `ZF(j) + Reinhardt` (choiceless) | `ZF(j) + Reinhardt` (choiceless) | Identical strength |
| **Total Blank-Tape States** | **287** (`36` core + `248` decoder + `3` `BB(3)` self-booter) | 325 | `-38` states (`-11.7%`) |
| **Defined Transitions / HALT** | `573` defined, strictly `1` unique global HALT `(44, 0)` | - | - |
| **Reachability / Sites / Depth** | `287/287` (`100%`) / `6,228` sites (`100%` PASS) / `max_depth = 40` | - | - |
| **Blank-Tape `BB(3)` Boot** | `pc=12` at step `7,263` (`W=40`), clean `FETCH_CMD` `pc=21` (`np=2`, other regs `0`) at step `71,879` (`W=181 >> 40`, `min_W_margin=+18`, `0` debris) | - | - |
| **Grammar Minimization** | CaDiCaL SAT minimization proved `Q = 286` unsatisfiable in this grammar | - | - |
| **Verbatim `.tbl` SHA-256** | `4d5370f9c5a24fa9f8c56e74c3ec33dd0cfbecad335c9d3bb1ac02c9d8d5173a` | - | - |
| **Canonical `.tm` SHA-256** | `ec8dd114f3ac541ac89a488c9e419f9368d9b970fec16299537fc3fbddc36a0a` | - | - |

---

## 2. Exact `MUL6P6` Language, Gödel Coding, and 4-Command Proof Enumerator

The machine uses the bijective 6-tag `MUL6P6` coding (`0, 1, 2`, `cI, cQ, cM, cE, cJ, cP`) and 4-command enumerator documented in [dc/PROOF.md](../dc/PROOF.md), with two changes:
- `tag == 1` (**`AX_ELEM`**): moves $`d \to a`$ (`d := 0, h := 1`), emits `PElem2^*(a)` directly into `t` (pushing old `t` onto `w`), and clears `a = d = h = 0` (no `DC_chain`).
- `cAxG_RDC(a, d, h)` bundles the 12 separate axioms `['vmq', 'jtot', 'jnontriv', 'pall', 'jfun', 'ext', 'a34j', 'found', 'pmem', 'a34q', 'vmj', 'pimp']` (separate `P-Imp` and `P-All`) with `cCoreQ(a, d, h)` under the 2-way guard $`a \neq d \land a \neq h`$.

---

## 3. Soundness and Completeness Proof

### Theorem 1 (Choice-Free Soundness in $`\mathrm{ZF}(j) + \mathrm{Reinhardt}`$)

Let $`(V, \in, j) \models \mathrm{ZF}(j) + \mathrm{Reinhardt}`$ (no `AC` and no `DC` required). Interpreting `cP(a, b)` as $`\mathrm{IsPureIn}(a)`$, every axiom emitted by `AX_MAIN` (including `d == h` edge cases) and `AX_ELEM` (`PElem2^*`) holds under all assignments. In particular, $`\neg\mathrm{cCoreQ}`$ (`G_B2(J)` witness hulls) holds in choiceless $`\mathrm{ZF}(j) + \mathrm{Found}`$ via Scott's trick: $`\mathrm{fiber}(u) := \{y \in V_{\alpha(u)} : \psi(u, y)\}`$, $`S_0 := \mathrm{fiber}(u_0)`$, $`S_{n+1} := \bigcup_{z \in S_n} \bigcup_{u \subseteq z} \mathrm{fiber}(u)`$ ($`u \in \mathcal{P}(z)`$), $`C := \bigcup_{n < \omega} S_n \in V`$ (using zero `AC` and zero `DC`). $`\square`$

### Theorem 2 (Completeness via Chang's Marked Quotient $`\mathcal{W} = \mathrm{WFPart}(Q(\emptyset))`$)

*(Remark: Direct `Ext + Found + G_B2(J)` on the raw quotient $`N = M / {\sim}`$ does not directly imply Separation, Replacement, or Union on $`N`$, as refuted by the explicit transitive class countermodel $`W^* := \{x \subseteq W^* : \lvert x \rvert \le \aleph_0 \lor \exists z \in x.\, \lvert z \rvert \ge \aleph_0\}`$, which satisfies every axiom of the raw calculus yet fails Separation on $`\{\omega\} \cup \{\{u\} : u \subseteq \omega \land \lvert u \rvert \ge \aleph_0\}`$. Passing to Chang's definable marked quotient $`\mathcal{W} := \mathrm{WFPart}(Q(e))`$ recovers full $`\mathrm{ZF}(\hat{j}) + \mathrm{Reinhardt}`$.)*

Let $`\mathcal{M} = (M, \sim, \in, J, P)`$ be any first-order model of the calculus.
1. **Equality Congruence and Raw Quotient $`N = M / {\sim}`$:** By `A34Q`, full two-sided `A34J`, `VMQ`, `VMJ`, and `Ext`, $`\sim`$ ($`\neg E`$) is a two-sided congruence for $`\{\in, J\}`$, yielding $`(N, =, \in, J) \models \mathrm{Ext} + \mathrm{Found} + \mathrm{GateHull}(J) + \mathrm{JTot} + \mathrm{JFun} + \mathrm{JNontriv} + \mathrm{PElem2}^*`$.
2. **Full $`k`$-Variable Pure-$`\{\in\}`$ Elementarity on $`N`$:** Eliminating $`\bot`$ via $`\bot_{\mathrm{pure}} := \forall v_u.\forall v_v.\,(v_v \notin v_u)`$ (using $`\emptyset \in \{\emptyset\}`$ from `GateHull`), `P-Mem + P-Imp + P-All` derives $`\mathrm{Pure}(\ulcorner\varphi^*\urcorner)`$ for all pure-$`\{\in\}`$ formulas. `PElem2^*` yields 2-variable pure-$`\{\in\}`$ elementarity, implying `J-Mem`, `J-Inj`, $`j(\{x\}) = \{j(x)\}`$, $`j(\{x, y\}) = \{j(x), j(y)\}`$, $`j(\langle x, y\rangle) = \langle j(x), j(y)\rangle`$, and full $`k`$-variable pure-$`\{\in\}`$ elementarity $`j : N \prec N`$.
3. **Full $`\mathrm{ZF}(\hat{j})`$ on $`\mathcal{W} := \mathrm{WFPart}(Q(e))`$ ($`e = \emptyset \in N`$):** `GateHull(J)` gives full `Separation(j_hat)` and `Collection(j_hat)` on $`\mathcal{W}`$ via `ZF171`'s `GateModel/Axioms.lean` and `WellFounded.lean`.
4. **Elementarity and Nontriviality of $`\hat{j} : \mathcal{W} \prec \mathcal{W}`$:** Since $`e = \emptyset`$, markedness, `Eqv(e)`, and `WFPart(Q(e))` are parameter-free pure-$`\{\in\}`$-definable, so $`j`$ descends to pure-$`\{\in\}`$ elementary $`\hat{j} : \mathcal{W} \prec \mathcal{W}`$. By the $`\in`$-induction lemma on $`N`$ (`GateHull` on $`R(u, v) \equiv (u=e \land v=y) \lor (\mathrm{IsSingletonOf}(u, v) \land \neg\Phi(v))`$ + `Found`), every $`x \in N`$ has a unique parameter-free pure-$`\{\in\}`$-definable marked copy $`\iota(x) \in \mathcal{W}`$ giving an injective embedding $`\iota : N \hookrightarrow \mathcal{W}`$ with $`\hat{j}(\iota(x)) = \iota(j(x))`$. Thus `JNontriv` on $`N`$ yields $`\hat{j} \neq \mathrm{id}`$ on $`\mathcal{W}`$.

Hence $`(\mathcal{W}, \in_Q, \hat{j}) \models \mathrm{ZF}(\hat{j}) + \mathrm{Reinhardt}`$, and $`\neg\mathrm{Halt}(\texttt{reinhardt\_nodc\_con.tm}) \iff \mathrm{Con}(\mathrm{ZF}(j) + \mathrm{Reinhardt})`$. $`\square`$

---

## 4. State Counts and 8-Suite Verification Certificates

Run the standalone `-O`-hardened 8-suite verifier via `ulimit -v 2097152 && python3 -IB verify_reinhardt.py` (`EXIT 0`, while `python3 -OIB verify_reinhardt.py` exits `1` with `RuntimeError`):

- **Suite 1 (Static, `.tbl`/`.tm` Bijection, Reachability, Core HW):** `287` blank-tape states (`36` core + `248` decoder + `3` `BB(3)` boot), `573` defined transitions, `287/287` reachable from state `0`, strictly `1` unique global HALT `(44, 0)`, `72/72` core HW exact, `0` static `homeGuard` violations, exact `.tbl == .tm` transition equality.
- **Suite 2 (Symbolic Bytecode and Finite-Model Audits):** Exact symbolic bytecode match for `ax_main` (all 12 `G_i` + `CoreQ`) and `ax_elem_dc` (`none`), `V_3` validity, and all 5 adversarial countermodels rejected.
- **Suite 3 (Guarded Concrete RM Suite, `s1 == s2 == 0`):** `SHIFT`, `MP`, guarded `tag=1` (`cP(1,0)=23` at `w=0`, `cQ(2,1)=49` at `w=276`), guarded `tag=3` (`cQ(0,0)=7` at `w=0`, `cI(0,0)=6` at `w=28`), and `wrap_ge2(0,1,2)` all pass.
- **Suite 4 (Exhaustive Pure-Python Site Audit):** `6,228/6,228` (`100%`) sites PASS (`max_fwd = 108`, `max_ret = 119`).
- **Suite 5 (Literal Blank-Tape C99 Lockstep):** Blank tape state `0` through `BB(3)` boot (`7,263` steps) plus `10,000` live RM steps equals `149,151,829` literal blank-tape C99 TM steps (`halted=0`, `0` tape debris).
- **Suite 6 (Unmodified Literal C99 Positive-Halt Probes):** `[MP(1), SHIFT]` halts in `654` RM / `539,517` TM steps (`final_pc=10`), and `SHIFT(1, 0)` halts in `20` RM / `2,789` TM steps (`final_pc=10`), `0` debris.
- **Suite 7 (Exact-`ZF171` Hilbert Refutation Compiler):** Test 1 (`T + bot -> HALT`, `19,026` commands), Test 2 (`T + (j=id)` vs live `cJNontriv -> HALT`, `275,092` commands), and Test 4 (live `Pure` + live `PElem2*` at `tag=1 -> HALT`, `1,433,167` commands).
- **Suite 8 (Blank-Tape `BB(3)` Warm-Up Window Safety):** Verifies monotonic window growth from `pc=12` (`step=7,263`, `W=40`) to clean `FETCH_CMD` `pc=21` (`step=71,879`, `W=181 >> 40`, `min_W_margin=+18`, `0` shrinks, `0` debris).

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
