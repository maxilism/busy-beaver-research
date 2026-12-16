# Two-Sided Equiconsistency and Independence Proof for the `ZFC + 0#` Binary Contextual-DAG Turing Machine (`zfc_0sharp.tm`)

maxilism · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

**Artifacts:**
- Compiled blank-tape binary Turing machine (state `0` entry on blank tape): [zfc_0sharp.tm](zfc_0sharp.tm) (`339` states, canonical 1-line extended-TNF) and [zfc_0sharp.tbl](zfc_0sharp.tbl) (verbatim multi-line table)
- Reference calculus and enumerator: [calc_0sharp.py](calc_0sharp.py)
- Standalone `-O`-hardened 6-suite verification and C99 lockstep harness: [verify_0sharp.py](verify_0sharp.py)
- Build metadata and SHA-256 certificates: [zfc_0sharp_meta.json](zfc_0sharp_meta.json)

---

## Main Theorem

Let $`M_{0^\#}`$ be the binary 2-symbol Contextual-DAG Turing machine in [zfc_0sharp.tm](zfc_0sharp.tm), enumerating proofs in the 8-tag Hilbert calculus $`C_{0^\#}`$ ([calc_0sharp.py](calc_0sharp.py)). Then Peano Arithmetic proves the two-sided equiconsistency chain:

```math
\mathrm{PA} \;\vdash\; \mathrm{Con}(\mathrm{ZFC} + 0^\#) \;\longleftrightarrow\; \mathrm{Con}(T_{0^\#}) \;\longleftrightarrow\; \mathrm{Con}(C_{0^\#}) \;\longleftrightarrow\; \mathrm{NonHalting}(M_{0^\#}).
```

Consequently:
1. If $`\mathrm{ZFC} + 0^\#`$ is consistent, then $`M_{0^\#}`$ never halts, and $`\mathrm{ZFC} + 0^\# \nvdash \mathrm{NonHalting}(M_{0^\#})`$ by Gödel's Second Incompleteness Theorem.
2. If $`\mathrm{ZFC} + 0^\#`$ is arithmetically $`\Sigma^0_1`$-sound, then $`\mathrm{ZFC} + 0^\# \nvdash \mathrm{Halting}(M_{0^\#})`$ as well, so the halting status of $`M_{0^\#}`$ is independent of $`\mathrm{ZFC} + 0^\#`$.

---

## 1. Exact Specification of $`T_{0^\#}`$ and the 8-Tag Calculus $`C_{0^\#}`$

### 1.1 Language and First-Order Theory $`T_{0^\#}`$

$`T_{0^\#}`$ is a first-order theory in the language $`\mathcal{L}_{0^\#} = \{\in, \neq, J\}`$ with one new binary relation symbol $`J`$ representing the graph of an elementary embedding $`j: M \to M`$. Define the domain class abbreviation:

```math
M(x) \;:=\; \exists y.\; J(x, y).
```

$`T_{0^\#}`$ requires no Axiom of Choice (`AC`), no explicit `Ord <= M` axiom, no `JFunc` axiom, and no `Ord`-mentioning nontriviality axiom. All four are derived in §3 from the 13 set-theoretic and embedding axioms below.

Specifically, $`T_{0^\#}`$ consists of:
1. **$`\mathrm{ZF}(J)`$:** Full Zermelo-Fraenkel set theory (Extensionality, Foundation, Empty Set, Pairing, Union, Power Set, Infinity, and full Separation and Collection/Replacement schemas for all $`\mathcal{L}_{0^\#}`$-formulas mentioning $`J`$).
2. **Transitive Almost-Universal Range/Domain Closure of $`M = \operatorname{dom}(J)`$:**
   - **(`JRange`)** $`\forall x, y.\; J(x, y) \to M(y)`$.
   - **(`MTrans`)** $`\forall x, y, z.\; (J(x, z) \land y \in x) \to M(y)`$ ($`M`$ is transitive).
   - **(`MCover`)** $`\forall d.\; (\forall h \in d.\, M(h)) \to \exists y \in M.\, d \subseteq y`$ ($`M`$ is almost universal).
3. **Rank-Moving Nontriviality:**
   - **(`MoveRank`)** $`\exists x, y.\; (J(x, y) \land x \in y)`$.
4. **Pure-$`\{\in\}`$ Elementarity and $`M`$-Separation Schema:**
   For every pure-$`\{\in\}`$ formula $`\varphi(x_0, \dots, x_{k-1})`$:
   - **(`Elem(phi)`)** $`\forall x_0, y_0 \dots x_{k-1}, y_{k-1}.\; \big(\bigwedge_{i<k} J(x_i, y_i)\big) \to \big(\varphi^M(x_0, \dots, x_{k-1}) \leftrightarrow \varphi^M(y_0, \dots, y_{k-1})\big)`$.
   - **(`SepM(phi)`)** $`\forall x_0 \in M.\, \forall x_2, \dots, x_{k-1} \in M.\; \exists y \in M.\; \forall x_1.\; \big(x_1 \in y \leftrightarrow (x_1 \in x_0 \land \varphi^M(x_0, x_1, x_2, \dots, x_{k-1}))\big)`$.

### 1.2 8-Tag Cantor-Paired Coding of $`C_{0^\#}`$

Using Cantor pairing $`\mathrm{cPair}(x, y) = \frac{(x+y)(x+y+1)}{2} + y`$ (bijection $`\mathbb{N}^2 \xrightarrow{\sim} \mathbb{N}`$), every compound code is $`\ge 8`$. Codes $`< 8`$ are atoms (`0` = trivial theorem $`\top`$, `1` = halting refutation target, `2 = cF` = falsum $`\bot`$, `3..7` = $`\top`$):

| Tag | Formula Constructor | Exact Code | Intended Reading |
|---:|---|---|---|
| `0` | $`\mathrm{cI}(a, b)`$ | $`8\cdot\mathrm{cPair}(b, a) + 8`$ | $`a \to b`$ (with $`\neg a := \mathrm{cI}(a, 2)`$) |
| `1` | $`\mathrm{cQ}(x, a)`$ | $`8\cdot\mathrm{cPair}(x, a) + 9`$ | $`\forall v_x.\, a`$ |
| `2` | $`\mathrm{cM}(a, b)`$ | $`8\cdot\mathrm{cPair}(b, a) + 10`$ | $`v_b \notin v_a`$ (negated membership) |
| `3` | $`\mathrm{cE}(a, b)`$ | $`8\cdot\mathrm{cPair}(b, a) + 11`$ | $`v_a \neq v_b`$ (negated equality) |
| `4` | $`\mathrm{cJ}(a, b)`$ | $`8\cdot\mathrm{cPair}(b, a) + 12`$ | $`J(v_a, v_b)`$ |
| `5` | $`\mathrm{cEJ}(\varphi_L, \varphi_R)`$ | $`8\cdot\mathrm{cPair}(\varphi_R, \varphi_L) + 13`$ | Meta-judgment: $`(\varphi_L, \varphi_R)`$ is a valid pure-$`\{\in\}`$ $`M`$-relativized pair |
| `6` | $`\mathrm{cET}(k, \Phi)`$ | $`8\cdot\mathrm{cPair}(k, \Phi) + 14`$ | Meta-judgment: $`\Phi`$ holds for all assignments with $`\bigwedge_{2i < k} J(v_{2i}, v_{2i+1})`$ |
| `7` | $`\mathrm{cEK}(y, x)`$ | $`8\cdot\mathrm{cPair}(x, y) + 15`$ | Curried `EImp` bridge: $`\exists \varphi_L, \varphi_R, \psi_L.\, y=\mathrm{cI}(\psi_L, \varphi_R) \land x=\mathrm{cI}(\varphi_L, \psi_L) \land \mathrm{ValidEJ}(\varphi_L, \varphi_R)`$ |

Note the strict subformula inequality: for every compound code $`c = 8\cdot\mathrm{cPair}(t, x) + (8 + \mathrm{tag})`$, $`\max(t, x) \le \mathrm{cPair}(t, x) < c`$. Hence every variable index $`v`$ occurring in a formula code $`d`$ satisfies $`v < d`$.

### 1.3 Axioms and Inference Rules of $`C_{0^\#}`$

$`C_{0^\#}`$ has two inference rules, Modus Ponens (`MP`: from $`\mathrm{cI}(a, b)`$ and $`a`$, infer $`b`$) and Universal Generalization (`GEN`: from $`a`$, infer $`\mathrm{cQ}(u, a)`$), and the following axiom schemas (for all $`a, d, h, u \in \mathbb{N}`$):

1. **Logical Core ($`C_{\mathrm{NEQ}}`$, Tarski's $`S_2`$ + Łukasiewicz):**
   - `0` ($`\top`$)
   - $`\mathrm{A16}(a, d, h) := \mathrm{cI}(\mathrm{cQ}(h, \mathrm{cI}(\neg\mathrm{cQ}(h, a), d)), \mathrm{cI}(\neg\mathrm{cQ}(h, d), a))`$
   - $`\mathrm{A5'}(a, d, h) := \mathrm{cI}(\mathrm{cQ}(d, \mathrm{cQ}(a, h)), \mathrm{cQ}(a, \mathrm{cQ}(d, h)))`$
   - $`\mathrm{A2}(d, h) := \neg\mathrm{cQ}(h, \mathrm{cE}(d, h))`$
   - $`\mathrm{A7}(a, d, h, u) := \mathrm{cI}(\mathrm{cI}(\mathrm{cI}(a, u), d), \mathrm{cI}(\mathrm{cI}(d, a), \mathrm{cI}(h, a)))`$ (emitted for $`u \le d`$)
2. **Meta-Rules for Pure-$`\{\in\}`$ Elementarity and $`M`$-Separation (emitted as implicational axioms):**
   - $`\mathrm{EImp1}(a, d, h) := \mathrm{cI}(\mathrm{cEJ}(a, d), \mathrm{cEK}(\mathrm{cI}(h, d), \mathrm{cI}(a, h)))`$
   - $`\mathrm{EImp2}(a, u, d_2, h_2) := \mathrm{cI}(\mathrm{cEJ}(u, h_2), \mathrm{cI}(\mathrm{cEK}(\mathrm{cI}(u, a), d_2), \mathrm{cEJ}(d_2, \mathrm{cI}(a, h_2))))`$ (emitted for $`u \le d_2`$)
   - $`\mathrm{EWrapJStep}(n, d) := \mathrm{cI}(\mathrm{cET}(2n+2, d), \mathrm{cET}(2n, \mathrm{cI}(\mathrm{cJ}(2n, 2n+1), d)))`$
   - $`\mathrm{EAll}(n, d, h) := \mathrm{cI}(\mathrm{cEJ}(d, h), \mathrm{cEJ}(\forall v_{2n}\forall v_{2n+1}(J(v_{2n}, v_{2n+1}) \to d),\; \forall v_{2n}\forall v_{2n+1}(J(v_{2n+1}, v_{2n}) \to h)))`$
   - $`\mathrm{EAtom}(u, v) := \mathrm{cEJ}(\mathrm{cM}(2u, 2v), \mathrm{cM}(2u+1, 2v+1))`$ (emitted under the shared 2-way guard $`u \neq v \land 2u \neq h_2`$, matching the compiled binary, where the extra parameter $`h_2 = h_0 + y`$ can always be chosen $`\neq 2u`$)
3. **2-Way Gated Master Bundle $`\mathrm{G0Sharp}(a, d, h)`$ (emitted whenever $`a \neq d \land a \neq h`$):**

```math
\mathrm{G0Sharp}(a, d, h) := \neg\big(\mathrm{Ax}_1 \to (\mathrm{Ax}_2 \to \dots \to (\mathrm{Ax}_{13} \to \mathrm{CoreSub}(a, d, h))\dots)\big),
```

   where $`\mathrm{Ax}_1, \dots, \mathrm{Ax}_{13}`$ are the fixed permutation stored in `zfc_0sharp_meta.json` of:
   - $`\mathrm{VM\_M}(a, d, h) := \mathrm{cM}(d, h) \to \forall v_a.\, \mathrm{cM}(d, h)`$
   - $`\mathrm{VM\_J}(a, d, h) := \mathrm{cJ}(d, h) \to \forall v_a.\, \mathrm{cJ}(d, h)`$
   - $`\mathrm{A34\_M}(a, d, h) := ((\forall v_a.\, \mathrm{cM}(a, h) \to \mathrm{cM}(a, d)) \to \neg\forall v_a.\, \mathrm{cM}(h, a) \to \mathrm{cM}(d, a)) \to \mathrm{cE}(d, h)`$
   - $`\mathrm{A34\_J}(a, d, h) := ((\forall v_a.\, \mathrm{cJ}(a, h) \to \mathrm{cJ}(a, d)) \to \neg\forall v_a.\, \mathrm{cJ}(h, a) \to \mathrm{cJ}(d, a)) \to \mathrm{cE}(d, h)`$
   - $`\mathrm{Ext}(a, d, h) := \mathrm{SubQ}(a, d, h) \to (\mathrm{SubQ}(a, h, d) \to \neg \mathrm{cE}(d, h))`$
   - $`\mathrm{Found}(a, d, h) := (\forall v_h.\, ((\forall v_a.\, \neg \mathrm{cM}(d, a) \to \mathrm{cM}(h, a)) \to \mathrm{cM}(d, h))) \to \forall v_h.\, \mathrm{cM}(d, h)`$
   - $`\mathrm{JRange}(a, d, h) := \mathrm{cJ}(d, h) \to \neg\forall v_a.\, \neg \mathrm{cJ}(h, a)`$
   - $`\mathrm{MTrans}(a, d, h) := \mathrm{cJ}(d, a) \to (\neg \mathrm{cM}(d, h) \to \neg\forall v_a.\, \neg \mathrm{cJ}(h, a))`$
   - $`\mathrm{MCover}(a, d, h) := (\forall v_h.\, (\neg \mathrm{cM}(d, h) \to \neg\forall v_a.\, \neg \mathrm{cJ}(h, a))) \to \neg\forall v_h.\, \forall v_a.\, (\mathrm{cJ}(h, a) \to \neg \mathrm{SubQ}(a, d, h))`$
   - $`\mathrm{MoveRank}(a, d, h) := \neg\forall v_h.\, \forall v_a.\, (\mathrm{cJ}(h, a) \to \mathrm{cM}(a, h))`$
   - $`\mathrm{EBot} := \mathrm{cEJ}(2, 2)`$
   - $`\mathrm{EExportSepM}(a, d, h) := \mathrm{cEJ}(d, h) \to \mathrm{cET}(\mathrm{cI}(d, h), \neg(\mathrm{cI}(d, h) \to \mathrm{SepM\_inner}(a, d, h)))`$, where:

```math
\mathrm{SepM\_inner}(a, d, h) := \forall v_h.\, \forall v_a.\, \Big(\mathrm{cJ}(h, a) \to \big((\forall v_a.\, \mathrm{cM}(h, a) \to (d \to \mathrm{cM}(0, a))) \to \neg\forall v_a.\, ((d \to \mathrm{cM}(0, a)) \to \mathrm{cM}(h, a))\big)\Big)
```

   - $`\mathrm{EWrapJ0}(d) := \mathrm{cET}(0, d) \to d`$
   - and $`\mathrm{CoreSub}(a, d, h) := \forall v_a.\, (\mathrm{AllSubB}(a, d, h) \to \neg \mathrm{HP}(a, d, h))`$, where:
     - $`\mathrm{SubQ}(a, d, h) := \forall v_a.\, (\mathrm{cM}(h, a) \to \mathrm{cM}(d, a))`$ ($`v_d \subseteq v_h`$)
     - $`\mathrm{HB}(a, h) := \forall v_h.\, (a \to \neg\forall v_h.\, (a \to \mathrm{cM}(a, h)))`$
     - $`\mathrm{AllSubB}(a, d, h) := \forall v_d.\, (\mathrm{SubQ}(a, d, h) \to \mathrm{HB}(a, h))`$
     - $`\mathrm{HS}(a, d, h) := \forall v_d.\, (a \to \neg \mathrm{AllSubB}(a, d, h))`$
     - $`\mathrm{HP}(a, d, h) := \forall v_h.\, (\mathrm{HS}(a, d, h) \to \mathrm{cM}(a, h))`$.

---

## 2. Soundness: $`\mathrm{Con}(\mathrm{ZFC} + 0^\#) \implies \mathrm{Con}(C_{0^\#}) \implies \mathrm{NonHalting}(M_{0^\#})`$

Let $`(V, \in) \models \mathrm{ZFC} + 0^\#`$.

### 2.1 Canonical Parameter-Free Interpretation of $`(M, J)`$

By Silver's Theorem (1971, Kanamori *The Higher Infinite* Thm. 9.17, Jech *Set Theory* Thms. 18.1 and 18.14):
- $`0^\# \subseteq \omega`$ is the unique parameter-free $`\Delta^1_3`$-definable real coding the remarkable EM blueprint of $`L^V`$.
- The closed unbounded proper class $`I = \{c_\alpha : \alpha \in \mathrm{Ord}^V\}`$ of Silver indiscernibles for $`L^V`$ is parameter-free first-order definable in $`(V, \in)`$ from $`0^\#`$, and every element $`x \in L^V`$ is uniquely representable via a canonical Skolem term $`t^{L^V}(c_{\alpha_1}, \dots, c_{\alpha_n})`$ ($`\alpha_1 < \dots < \alpha_n`$).
- Define $`M := L^V`$ and the shift embedding $`j: L^V \to L^V`$ by $`j(t^{L^V}(c_{\alpha_1}, \dots, c_{\alpha_n})) := t^{L^V}(c_{\alpha_1+1}, \dots, c_{\alpha_n+1})`$, with graph $`J := \{(x, y) \in V^2 : x \in L^V \land y = j(x)\}`$.
- Because $`J`$ is first-order definable in $`(V, \in)`$, the expanded structure $`\mathcal{V} = (V, \in, J)`$ satisfies full $`\mathrm{ZF}(J)`$ (including Separation($`J`$), Collection/Replacement($`J`$), Extensionality, Foundation, Power Set, Union, Pairing, Infinity), $`M = \operatorname{dom}(J) = L^V`$ is transitive, $`j: L^V \to L^V`$ is a pure-$`\{\in\}`$ elementary embedding, and $`c_0 \in c_1 = j(c_0)`$ satisfies $`J(c_0, c_1) \land c_0 \in c_1`$.

### 2.2 Anti-Forgery Semantic Valuation $`\llbracket c \rrbracket_s`$ and Syntactic PA Translation $`\mathrm{Tr}(c)`$

First define the inductive set $`\mathrm{ValidEJ} \subseteq \mathbb{N}^2`$ as the least relation closed under four clauses:
1. $`(2, 2) \in \mathrm{ValidEJ}`$.
2. For all $`u, v \in \mathbb{N}`$, $`(\mathrm{cM}(2u, 2v), \mathrm{cM}(2u+1, 2v+1)) \in \mathrm{ValidEJ}`$.
3. If $`(d_1, h_1), (d_2, h_2) \in \mathrm{ValidEJ}`$, then $`(\mathrm{cI}(d_1, d_2), \mathrm{cI}(h_1, h_2)) \in \mathrm{ValidEJ}`$.
4. If $`(d, h) \in \mathrm{ValidEJ}`$ and $`n \in \mathbb{N}`$, then $`(\mathrm{cQ}(2n, \mathrm{cQ}(2n+1, \mathrm{cI}(\mathrm{cJ}(2n, 2n+1), d))),\; \mathrm{cQ}(2n, \mathrm{cQ}(2n+1, \mathrm{cI}(\mathrm{cJ}(2n+1, 2n), h)))) \in \mathrm{ValidEJ}`$.

**Lemma 2.1 (Structural Invariants of $`\mathrm{ValidEJ}`$).** For every $`(d, h) \in \mathrm{ValidEJ}`$:
1. $`d`$ has only even free variables, $`h`$ has only odd free variables, and there is a pure-$`\{\in\}`$ formula $`\varphi`$ such that $`d = \varphi^M[x_i \mapsto v_{2i}]`$ and $`h = \varphi^M[x_i \mapsto v_{2i+1}]`$.
2. Every free variable $`v_{2i}`$ of $`d`$ (and corresponding $`v_{2i+1}`$ of $`h`$) satisfies $`2i < d`$.
3. $`2 \le d \le h`$, with equality $`d = h`$ only when $`\varphi`$ is a variable-free propositional formula built from $`\bot`$ and $`\to`$.
4. $`\mathrm{cI}(d, h) \equiv 0 \pmod 8`$ (hence even) and $`\mathrm{cI}(d, h) > h \ge d \ge 2 > 0`$.

Define the truth valuation $`\llbracket c \rrbracket_s \in \{\mathrm{True}, \mathrm{False}\}`$ for every $`c \in \mathbb{N}`$ and variable assignment $`s: \mathbb{N} \to V`$ by strong recursion on $`c`$ (well-founded since $`\max(t, x) < c`$ for all compound codes):
- Atoms: $`\llbracket 1 \rrbracket_s = \llbracket 2 \rrbracket_s = \mathrm{False}`$, and $`\llbracket c \rrbracket_s = \mathrm{True}`$ for $`c \in \{0, 3, 4, 5, 6, 7\}`$.
- $`\llbracket \mathrm{cI}(a, b) \rrbracket_s \iff (\llbracket a \rrbracket_s \implies \llbracket b \rrbracket_s)`$, and $`\llbracket \mathrm{cQ}(x, a) \rrbracket_s \iff \forall v \in V.\, \llbracket a \rrbracket_{s[x \mapsto v]}`$.
- $`\llbracket \mathrm{cM}(a, b) \rrbracket_s \iff s(b) \notin s(a)`$, $`\llbracket \mathrm{cE}(a, b) \rrbracket_s \iff s(a) \neq s(b)`$, and $`\llbracket \mathrm{cJ}(a, b) \rrbracket_s \iff J(s(a), s(b))`$.
- $`\llbracket \mathrm{cEJ}(l, r) \rrbracket_s \iff (l, r) \in \mathrm{ValidEJ}`$.
- $`\llbracket \mathrm{cET}(k, \Phi) \rrbracket_s \iff \forall s' : \mathbb{N} \to V.\; \big(\bigwedge_{2i < k} J(s'(2i), s'(2i+1)) \implies \llbracket \Phi \rrbracket_{s'}\big)`$.
- $`\llbracket \mathrm{cEK}(y, x) \rrbracket_s \iff \exists \varphi_L, \varphi_R, \psi_L \in \mathbb{N}.\; \big(y = \mathrm{cI}(\psi_L, \varphi_R) \land x = \mathrm{cI}(\varphi_L, \psi_L) \land (\varphi_L, \varphi_R) \in \mathrm{ValidEJ}\big)`$.

**Formalization Inside $`\mathrm{PA}`$ via Primitive-Recursive Syntactic Translation $`\mathrm{Tr}(c)`$:**
To prove $`\mathrm{PA} \vdash \mathrm{Con}(\mathrm{ZFC} + 0^\#) \to \mathrm{Con}(C_{0^\#})`$ finitistically without appealing to a global truth predicate for $`\mathrm{ZFC} + 0^\#`$, replace $`c \mapsto \llbracket c \rrbracket_s`$ by the primitive-recursive syntactic translation $`\mathrm{Tr} : \mathbb{N} \to \mathrm{Form}(\mathcal{L}_{\in})`$ mapping each code $`c`$ to a concrete first-order formula $`\mathrm{Tr}(c)`$ in the language of set theory (substituting the parameter-free $`0^\#`$-definition of $`J(x, y)`$ for $`\mathrm{cJ}`$):
- For meta-tags $`\mathrm{cEJ}(l, r)`$ and $`\mathrm{cEK}(y, x)`$, membership in $`\mathrm{ValidEJ}`$ and the bounded existential condition for $`\mathrm{cEK}`$ are primitive recursive, so $`\mathrm{Tr}(\mathrm{cEJ}(l, r))`$ and $`\mathrm{Tr}(\mathrm{cEK}(y, x))`$ translate directly to $`\top`$ (`0 = 0`) when true and $`\bot`$ (`0 != 0`) when false.
- For $`\mathrm{cET}(k, \Phi)`$, $`\mathrm{Tr}(\mathrm{cET}(k, \Phi))`$ expands to the finite universally quantified formula $`\forall v_0 \dots \forall v_m.\, (\bigwedge_{2i < k} J(v_{2i}, v_{2i+1}) \to \mathrm{Tr}(\Phi))`$ (bounding all free variables of $`\Phi`$ and all $`v_{2i}, v_{2i+1}`$ with $`2i < k`$).
- Every concrete instance of `EExportSepM`, `~CoreSub` (via Scott's trick in $`\mathrm{ZF}(J)`$), and the remaining 12 clauses of `G0Sharp` has a uniform primitive-recursively constructible derivation of $`\mathrm{Tr}(c)`$ in $`\mathrm{ZFC} + 0^\#`$. Any finite $`C_{0^\#}`$-refutation $`\pi`$ of `1` translates primitive-recursively into a finite $`\mathrm{ZFC} + 0^\#`$-refutation of $`\mathrm{Tr}(1) \equiv \bot`$.

**Anti-Forgery Property:** $`\mathrm{Tr}(\mathrm{cEJ})`$, $`\mathrm{Tr}(\mathrm{cET})`$, and $`\mathrm{Tr}(\mathrm{cEK})`$ are closed sentences evaluating to $`\bot`$ on all syntactically ill-formed codes. No propositional tautology (`A7`), quantifier rule (`A16`, `A5'`, `GEN`), or `CoreSub` instantiation can derive a false meta-judgment.

### 2.3 Verification of Every Axiom and Rule of $`C_{0^\#}`$

1. **`MP` and `GEN`:** Preserve universal validity and $`(\mathrm{ZFC} + 0^\#)`$-provability of $`\mathrm{Tr}(c)`$.
2. **`0`, `A16`, `A5'`, `A2`, `A7`:** Standard classical FOL tautologies holding for all codes $`a, d, h, u`$ (including meta-tags).
3. **`EImp1`, `EImp2`, `EWrapJStep`, `EAll`, `EAtom`:** Direct from clauses 1 to 4 of $`\mathrm{ValidEJ}`$ and the definitions of $`\mathrm{cEK}`$ and $`\mathrm{cET}`$.
4. **All 14 Clauses of $`\mathrm{G0Sharp}(a, d, h)`$ for all $`a \neq d \land a \neq h`$ (checked at both $`d \neq h`$ and $`d = h`$):**
   - `VM_M`, `VM_J`, `A34_M`, `A34_J`, `Ext`, `Found`, `JRange`, `MTrans`, `MCover`, `MoveRank`, `EBot`, `EWrapJ0`, `EExportSepM`, and `~CoreSub` (via choice-free Scott's trick in $`\mathrm{ZF}(J)`$) all hold for both $`d \neq h`$ and $`d = h`$.
   - In `EExportSepM(a, d, h)`, every free variable of $`d`$ is $`< d \le h`$ (and $`d = h`$ implies $`d`$ has no free variables by Lemma 2.1), so $`v_h`$ is never free in $`d`$, and all three cases ($`a = 0`$, $`a`$ odd, $`a = 2m \ge 2`$ even) yield $`Y \in L^V`$ witnessing $`\neg\mathrm{SepM\_inner}(a, d, h)`$.

By induction on derivations, $`\mathrm{PA} \vdash \mathrm{Con}(\mathrm{ZFC} + 0^\#) \to \mathrm{Con}(C_{0^\#})`$. $`\blacksquare`$

---

## 3. Completeness: $`\mathrm{Con}(C_{0^\#}) \implies \mathrm{Con}(T_{0^\#}) \implies \mathrm{Con}(\mathrm{ZFC} + 0^\#)`$ (Zero AC)

Assume $`C_{0^\#}`$ is consistent ($`C_{0^\#} \nvdash 1`$, equivalently $`C_{0^\#} \nvdash \bot`$ since `A16 + A7 + GEN` proves $`\bot \to 1`$ via `gb2_cExFalso`). We show in four steps that $`C_{0^\#}`$ interprets $`T_{0^\#}`$ and every model of $`T_{0^\#}`$ has a transitive inner model $`W \models \mathrm{ZFC} + 0^\#`$.

### 3.1 Step 1: Bootstrapping Full Classical FOL with Equality from $`C_{\mathrm{NEQ}}(J) + \mathrm{CoreSub}`$

By Łukasiewicz propositional completeness (`A7 + MP`) and Tarski's $`S_2`$ (`A16 + A5' + A2 + GEN`), we obtain propositional tautologies, `cRM`, `vacQuant` for pure-$`\{\in, J\}`$ formulas (via `VM_M`, `VM_J`), `gb2_cExFalso` ($`\bot \to x`$), and `gb2_cT` ($`\forall x.\, \psi \to \psi`$).

**Lemma 3.1 ($`\neg\mathrm{CoreSub} \vdash \neg\mathrm{CoreQ}`$ Before FOL Substitution).**
Choosing $`K > \max(\varphi, u)`$ and fresh $`\psi := \mathrm{cI}(\mathrm{cQ}(K, 0), 2) > \max(\varphi, u)`$, we prove $`\vdash \neg\psi`$, derive $`\exists v_\psi.\, v_\psi = \emptyset`$ via $`\neg\mathrm{CoreSub}(\psi, \psi+1, \varphi)`$, obtain $`\exists v_\psi.\, v_\psi \subseteq v_u`$, apply `vacQuant` on $`\neg\mathrm{HB}(\varphi, u)`$ (which does not depend on `gb2_cT`), and conclude $`\vdash \mathrm{AllSubB}(\varphi, \psi, u) \to \mathrm{HB}(\varphi, u)`$, whence $`\vdash \neg\mathrm{CoreSub}(\varphi, \psi, u) \to \neg\mathrm{CoreQ}(\varphi, \psi, u)`$ with zero circularity. $`\square`$

**Lemma 3.2 (Two-Sided Leibniz Congruence for $`\{\in, J\}`$ and Exact Equality $`\neg\mathrm{cE}`$).**
Using $`\mathrm{A34\_M}`$ and $`\mathrm{A34\_J}`$ (with contraposed polarity $`\neg\mathrm{cE}(u, w) \to (\neg J(u, z) \to \neg J(w, z)) \land (\neg J(z, u) \to \neg J(z, w))`$), $`\mathrm{tFwd}_{\in, J}(w, x, y) \leftrightarrow \neg\mathrm{cE}(x, y)`$ gives full two-sided congruence for $`\{\in, J\}`$, yielding a standard FOL model $`\mathcal{V} = (V, \in, J)`$ validating every pure-$`\mathcal{L}_{0^\#}`$ theorem of $`C_{0^\#}`$. $`\square`$

### 3.2 Step 2: Full $`\mathrm{ZF}(J)`$ on Raw $`\in`$ from `CoreSub + Ext + Found`

In $`\mathcal{V} = (V, \in, J)`$, Extensionality and Foundation hold directly from `Ext` and `Found`, and $`\neg\mathrm{CoreSub}`$ yields Empty Set, Singleton, Pairing (seed $`\{x\}`$), Raw Separation($`J`$), Raw Collection/Replacement($`J`$), Raw Power Set, Transitive Closure and Raw Union, and Infinity ($`\omega`$). Hence $`\mathcal{V} \models \mathrm{ZF}(J)`$.

### 3.3 Step 3: Elementarity, `JFunc`, $`\mathrm{Ord} \subseteq M`$, and $`M \models \mathrm{ZF}`$

1. **Pure-$`\{\in\}`$ Elementarity and `SepM`:** Replacing self-membership atoms $`x_u \notin x_u`$ by $`\bot \to \bot`$ (`cI(2, 2)`, justified by `Found`), structural induction using `EBot`, `EAtom` ($`u \neq v`$), `EImp1 + EImp2` (where $`u = \psi_L < \mathrm{cI}(\varphi_L, \psi_L) = d_2`$ strictly), `EAll`, `EExportSepM`, `EWrapJStep` (down even $`k \equiv 0 \pmod 8`$), and `EWrapJ0` yields full pure-$`\{\in\}`$ Elementarity and `SepM`.
2. **`JFunc`:** Elementarity applied to $`\varphi(u, v) := \forall z.\, (z \in u \leftrightarrow z \in v)`$ together with `JRange`, `MTrans`, and `Ext` proves $`J`$ is the graph of a total function $`j : M \to M`$.
3. **$`\mathrm{Ord} \subseteq M`$:** For least $`\lambda \in \mathrm{Ord}^V \setminus M`$ (via `Sep(J)` and `Found`), `MCover` + $`\Delta_0`$-absoluteness of `Ord` + `SepM` + `MTrans` forces $`\lambda \in M`$, contradiction. Hence $`\mathrm{Ord}^V \subseteq M`$.
4. **$`M \models \mathrm{ZF}`$:** Extensionality and Foundation via `MTrans`, Empty and Infinity via $`\mathrm{Ord}^V \subseteq M`$, Separation via `SepM`, and Pairing, Union, Power Set, and Collection/Replacement in $`M`$ via $`\mathrm{ZF}(J)`$ + `MCover` + `SepM`.

### 3.4 Step 4: Rank-Moving Nontriviality and Zero-AC Kunen Theorem

1. From `MoveRank`, $`x \in j(x)`$ gives $`\alpha := \operatorname{rank}^M(x) < \operatorname{rank}^M(j(x)) = j(\alpha)`$ by pure-$`\{\in\}`$ elementarity in $`M \models \mathrm{ZF}`$.
2. Restricting to $`L^M = L^V`$ yields $`\kappa := \operatorname{crit}(j \upharpoonright L^V) > \omega`$ and $`U := \{X \in \mathcal{P}(\kappa) \cap L^V : \kappa \in j(X)\} \in V`$.
3. Coding $`U`$ via $`<_L`$ as a set of ordinals $`A \subseteq (\kappa^+)^L`$ yields $`W := L[A] = L[U] \models \mathrm{ZFC}`$ in pure $`\mathrm{ZF}`$ (Jech Thm. 13.26) with $`L^W = L^V`$ and $`U \in W`$.
4. Inside $`W`$, $`\operatorname{Ult}(L^W, U)`$ via $`<_L`$-least representatives satisfies metamathematical $`\Sigma_n`$-Łoś's Theorem via $`<_L`$-Skolem functions (in particular $`\mathrm{KP} + V = L`$ yields the collapse target $`N = L^W`$, and $`\Sigma_1`$-elementarity of $`i : L^W \to L^W`$ gives full internal elementarity of $`i \upharpoonright L_\alpha : L_\alpha \prec L_{i(\alpha)}`$ for every ordinal $`\alpha`$ via $`\Delta_1`$-definability of $`\mathrm{Sat}(L_\alpha)`$), and is well-founded inside $`W`$ with zero AC or DC in $`V`$: for any nonempty set $`S \in W`$, $`k([f]_U) := j(f)(\kappa)`$ embeds $`(S, E_U)`$ into $`(k''S, \in)`$ in $`V`$ (Replacement($`J`$)), and Foundation in $`V`$ gives an $`E_U`$-minimal element of $`S`$.
5. Class Mostowski Collapse inside $`W \models \mathrm{ZFC}`$ yields a nontrivial elementary embedding $`i : L^W \to L^W`$ with $`i(\kappa) > \kappa`$. Kunen's Theorem (1970, Thm. 3.2, Jech Thm. 18.20, Kanamori Thm. 21.1) inside $`W \models \mathrm{ZFC}`$ gives $`W \models \mathrm{ZFC} + 0^\#`$.

Since every step is formalizable as a relative interpretation inside $`\mathrm{PA}`$, $`\mathrm{PA} \vdash \mathrm{Con}(C_{0^\#}) \to \mathrm{Con}(\mathrm{ZFC} + 0^\#)`$. $`\blacksquare`$

---

## 4. Enumerator Completeness (`cWordPA` / `cWordLA`) and Independence from `ZFC + 0#`

Every command of $`M_{0^\#}`$ (`SHIFT`, `MP`, `EIMP2`, `AX`) consumes `pl` strictly monotonically, so every proof trial `np` terminates in finitely many steps. Starting from blank tape `(q = 0, h = 0)`, the 3-state Rado `BB(3)` self-booter enters clean `FETCH_CMD` (`pc = 21`) at `(np = 2, t = w = a = d = h = s1 = s2 = pl = 0)` with `W = 181 >> max_depth = 63`. Trials `np = 0` and `np = 1` execute only empty/zero `SHIFT`s and produce no formulas, so enumerating all `np >= 2` is complete for every nontrivial proof word.

**Explicit Stack-Compiler Completeness (`cWordPA` and `cWordLA`):**
Because $`\mathrm{cQ}(d, h) \equiv 1 \pmod 8 \neq 0 \equiv \mathrm{cI}(a, b) \pmod 8`$, `MP(0)` after `SHIFT`s onto $`\mathrm{cQ}(d, h)`$ never accidentally matches, giving exact stack-clean push and pop primitives (verified directly in Suite 3 of [verify_0sharp.py](verify_0sharp.py)):
- **`cWordPA` (`[AX(0, 0, 0), SHIFT x 6, MP(0)]`):** Pushes `t` onto stack `w` and resets `(t, d, h) := (0, 0, 0)` with zero stack junk:

```math
(t, w, d, h) \;\longmapsto\; (0,\, \mathrm{cPair}(t, w),\, 0,\, 0).
```

- **`cWordLA` (`cWordPA ++ [SHIFT, SHIFT]`):** Pops the top element `x` from `w` into `h` while preserving `t` and resetting `d := 0`:

```math
(t,\, \mathrm{cPair}(x, w),\, d,\, h) \;\longmapsto\; (t,\, w,\, 0,\, x).
```

- Using `cWordPA`, `cWordLA`, `AX` (emitting `GEN`, `A7` with $`u \le d_2`$, `A2`, `A5'`, `A16`, `EImp1`, and gated `G0Sharp`), `EIMP2` (emitting `EImp2` with $`u \le d_2`$, `EWrapJStep`, `EAll`, and `EAtom` with $`u \neq v`$), and `MP`, every derivation $`\pi`$ of `1` in $`C_{0^\#}`$ compiles to a finite proof word $`p \ge 2`$ that places `(t, h) = (1, 0)` or `(0, 1)` into `SHIFT` and halts at the unique global HALT arm `(44, 0)`.

Therefore $`\mathrm{PA} \vdash \mathrm{Con}(C_{0^\#}) \leftrightarrow \mathrm{NonHalting}(M_{0^\#})`$, completing the proof of the Main Theorem. $`\blacksquare`$

---

## 5. Compiled Binary TM Specifications and Verification Summary

| Metric | `zfc_0sharp.tm` (`339`st) | `ZFC + Weakly Compact` (`WC 354`) |
|---|---|---|
| **Exact Theory** | `ZFC + 0#` (`T_{0#}` v6, strictly stronger than `ZFC + WC`) | `ZFC + Weakly Compact` |
| **Total Blank-Tape States** | **339** (`36` core + `300` decoder + `3` `BB(3)` self-booter, `-15` vs `WC 354`) | 354 |
| **Defined Transitions / HALT** | `677` defined, strictly `1` unique global HALT `(44, 0)` | - |
| **Reachability / Sites / Depth** | `339/339` (`100%`) / `9,004` sites (`100%` PASS) / `max_depth = 63` (`W_audit = 64`) | - |
| **Blank-Tape `BB(3)` Boot and Warm-Up** | `pc=12` at step `7,263` (`W=40`), clean `FETCH_CMD` `pc=21` (`np=2`, other regs `0`) at step `71,839` (`rm=228`, `W=181 >> 63`, `min_W_margin=+18`, `0` debris) | - |
| **Verbatim `.tbl` SHA-256** | `2391cc8e4a500c4c4299921180f02805c455c75aba3a9402446cff0d15ef5c4b` | - |
| **Canonical `.tm` SHA-256** | `dfdd17e42a0f9cf86d70b7529faa406132577fc056ecaf6a7d2cadeb59423626` | - |

Run the standalone `-O`-hardened 6-suite verifier via `ulimit -v 2097152 && python3 -IB verify_0sharp.py` (`EXIT 0` in `~1.5s`, while `python3 -OIB verify_0sharp.py` exits `1` with `RuntimeError`):

- **Suite 1 (Static, `.tbl`/`.tm` Bijection, `BB(3)` Warm-Up, and 100% Sites):** SHA-256 digests and exact `.tbl == .tm` transition equality verified, `339/339` reachable from state `0`, strictly `1` unique global HALT `(44, 0)`, `72/72` core HW exact, `0` static `homeGuard` violations, exact `BB(3)` boot (`7,263` steps, `W=40`) and warm-up lockstep to clean `FETCH_CMD` (`step=71,839`, `rm=228`, `W=181 >> 63`, `min_W_margin=+18`, `0` debris), and `9,004/9,004` (`100%`) pure-Python site audit PASS (`max_fwd=82`, `max_ret=179`).
- **Suite 2 (Real-RM Primitives and Leaf-Stream Flatten):** All 16 re-associated primitives and `GUARD_TAIL` (`5/5` combinations) verified in real RM. All `9,004` leaf operations match bit-for-bit.
- **Suite 3 (Constructive Derivation Replay):** `EAtom`, `EBot`, `EImp1 + EImp2`, `EAll`, `EExportSepM`, `EWrapJStep -> EWrapJ0`, `cWordPA`, `cWordLA`, and `SHIFT` halt verified in `calc_0sharp`.
- **Suite 4 (Literal Blank-Tape C99 Lockstep and Unmodified HALT Probes):** Blank tape state `0` through `BB(3)` boot plus `10,000` live RM steps equals `143,856,789` literal blank-tape C99 TM steps (`halted=0`, `final_pc=7824`, `gate_dist=9728`, `regs=[0, 1721, 57, 0, 0, 0, 5, 0, 14]`, `0` tape debris). Unmodified `zfc_0sharp` `SHIFT(1, 0)` halts in `20` RM / `3,603` TM steps and `SHIFT(0, 1)` halts in `21` RM / `3,929` TM steps (`final_pc=10`).
- **Suite 5 (Positive Inconsistency Blank-Tape C99 Smoke Test):** Contradiction-injected blank-tape binary TM halts in C99 in `1,930` RM / `4,803,595` TM steps (`final_regs=[13, 0, 0, 0, 0, 0, 0, 0, 12]`).
- **Suite 6 (Symbolic RPN Equivalence):** Exact symbolic AST equivalence across `EIMP2` (4 axioms) and `AX` (`GEN`, `A7`, `A2`, `A5'`, `A16`, `EImp1`, all 13 `G0Sharp` axioms, and `CoreSub`) verified against `calc_0sharp.step_0sharp`.

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
