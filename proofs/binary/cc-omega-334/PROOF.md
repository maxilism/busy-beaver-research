# Mathematical Soundness & Verification Proof: Pure Textbook `CC_ω` (`nc5-CC_ω v8`, `> CoC > D^5(99)`) Champion (`BB(334)`)

**Author:** maxilism · CC BY 4.0 ([LICENSE](LICENSE))

## 1. Theorem Statement

The 334-state, 2-symbol Turing machine in `table.json` (`CCW-334`, `1RB`-start `rows[0][0] == [1, "R", 1]`, binary alphabet `{0, 1}`, `334/334` states reachable from state `0`, unique halt `Z` on symbol `0` at state `317 = eval_offset + 34`) halts on the blank tape $`0^\infty`$ after strictly more than $`D_{\mathrm{Loader}}^5(99)`$ steps:

```math
S(\mathrm{CCW\text{-}334}) \ge 7{,}637{,}139{,}417 + 4 \cdot W_{\mathrm{v8}}^{16}(2) + 3 > W_{\mathrm{v8}}^{16}(2) > W_{\mathrm{orig}}^{16}(2) > C^{16}(2) > C^{15}(2) > D_{\mathrm{Loader}}^5(99),
```

where $`W_{\mathrm{v8}}(n)`$ is the bounded-depth term-size growth function of the **pure textbook Calculus of Constructions with $`\omega`$ universes (`CC_ω`)** in the shifted `nc5-CC_ω v8` worker, $`W_{\mathrm{orig}}(n)`$ is the unshifted reference `CC_ω` growth function, and $`C(n)`$ is the unshifted reference strict CoC growth function. Mapping $`S_0 \mapsto \mathrm{Prop}`$ and $`S_{k+1} \mapsto \mathrm{Type}_k`$ embeds textbook `CC_ω` directly into Luo's Extended Calculus of Constructions (ECC), preserving every object-level $`\beta`$-step, so strong normalization and halting are provable in pure $`\mathrm{ZFC}`$ directly via Luo's strong normalization theorem for ECC (1990, Theorem 5.2.13) together with Ken et al.'s independent principal-types result (Theorem 4.5). Note that the Loader chain above compares numeral lower bounds without ordering the full runtimes of the `CoC` and `CC_ω` Turing machines.

**State-numbering and unreachable-state pruning (`335 -> 334` conjugate):** `CCW-334` is obtained from its pre-pruning `335`-state conjugate by deleting unreachable state `270` (`INC_1`, whose sole incoming edge was its own `1`-arm carry self-loop `(270, 1) -> (0, R, 270)` because `best.slp` contains zero rules with right child `1`) and subtracting `1` from every numeric target greater than `270`. This conjugates every transition on every run from initial state `0`, preserving exact step counts, head positions, tape contents, and halting. The table in `table.json` satisfies the `1RB`-start normalization `rows[0][0] == [1, "R", 1]`, not strict BBChallenge execution-order TNF numbering. Tracing from the blank tape visits states `[0, 1, 261, 262, ...]` (`first_out_of_order = (2, 261)`). State relabeling is purely cosmetic and does not affect the state count or halting behavior.

## 2. Logical Kernel: 100% Pure Textbook `CC_ω` PTS

We enumerate derivations of the exact textbook functional Pure Type System `CC_ω`:
- **Sorts:** $`\mathcal{S} = \{S_0, S_1, S_2, \dots\}`$ (where $`S_0 = \star`$ is impredicative $`\mathrm{Prop}`$ and $`S_{k+1} = \mathrm{Type}_k`$).
- **Axioms:** $`\mathcal{A} = \{ (S_i, S_{i+1}) \mid i \ge 0 \}`$.
- **Product Rules:**
  - $`(S_i, S_0, S_0)`$ for all $`i \ge 0`$ (impredicative $`\mathrm{Prop}`$ quantification),
  - $`(S_i, S_j, S_{\max(i, j)})`$ for all $`i \ge 0, j \ge 1`$ (predicative $`\mathrm{Type}_j`$ quantification).

Strict Calculus of Constructions ($`\lambda C`$) is the literal sub-PTS on sorts $`\{S_0, S_1\}`$ with axiom $`\{(S_0, S_1)\}`$ and rules $`\{(S_0, S_0, S_0), (S_1, S_0, S_0), (S_0, S_1, S_1), (S_1, S_1, S_1)\}`$.

## 3. Soundness of `nc5-CC_ω v8` Automath ($`\lambda = \Pi`$) 4-Shape `Cons` Encoding

Every well-typed `CC_ω` normal-form term is encoded as a `Cons = C x y` Scott binary tree (`Nil = N = \n c. n`, `S x = C N x`, `s0 = S N = C N N`):

| Constructor | `v8` Tree Encoding | Outer `(x, y)` Shape | Leaf Count `L(t)` |
|---|---|---|---|
| `Srt 0` ($`\star`$) | `s0 = C N N` | `(N, N)` | `2` |
| `Srt (k+1)` ($`\mathrm{Type}_k`$) | `S (Srt k) = C N (Srt k)` | `(N, Cons)` | `k + 3` |
| `Bind a b` ($`\lambda / \Pi`$) | `C (C a b) N` | `(Cons, N)` (**unique**) | `L(a) + L(b) + 1` |
| `Var k` | `C s0 (S k) = C (C N N) (C N (S^k N))` | `(Cons [x.1=N], Cons)` | `k + 4` |
| `App u v` | `C u v` | `(Cons [x.1=Cons], Cons)` | `L(u) + L(v)` |

### Lemma 1 (Strict Disjointness of `Bind`, `Var`, and `App` at All Stages $`D \ge 0`$)
1. **Disjointness of `App u v` and `Bind a b` (`v != N`):** Every encoded `CC_ω` term constructor (`Srt 0`, `Srt (k+1)`, `Bind`, `Var`, `App`) is a `Cons` node, so no well-typed term is ever `N`. Therefore, in every well-typed application `App u v = C u v`, the argument `v` is never `N`, proving strict disjointness from `Bind a b = C (C a b) N` (whose second component is `N`).
2. **Disjointness of `App u v` and `Var k` (`u.1 != N`):** In any well-typed `CC_ω` judgment $`\Gamma \vdash u\,v : T`$, the function head $`u`$ must have a $`\Pi`$-type $`\Pi(x:A).\,B`$. Because every sort $`S_k`$ has type $`S_{k+1}`$ (never $`\beta`$-convertible to a $`\Pi`$-type by Church-Rosser), $`u`$ is never a sort $`S_k`$. Since sorts $`S_k`$ are the only encoded terms with `x.1 == N`, every well-typed application `App u v = C u v` satisfies `u.1 = Cons`, whereas every `Var k = C s0 (S k)` has `s0.1 = N`. Also in the synthetic call `hv (C T1 u)`, $`T_1 = \mathsf{Bind}\,A_1\,B_1 = \mathsf{C}\,(\mathsf{C}\,A_1\,B_1)\,\mathsf{N}`$ has `T1.1 = C A1 B1 = Cons` and `u = Cons`, so it also dispatches cleanly to `app_br`.

### Lemma 2 (`hv` Contraction Safety: No Non-$`\Pi`$-Typed Head Reduction and Synthetic `T1` Substitution)
In `hv (C t1 u)` and every recursive `app_br` call during hereditary substitution, the evaluated head `ra = hf x` has a $`\Pi`$-type by subject reduction, so `hv` never reduces a head that lacks a $`\Pi`$-type: `ra` can neither be `Srt 0 = C N N` nor a $`\Pi`$-type term (every $`\Pi`$-type has a sort type $`S_k`$, never a $`\Pi`$-type). Hence `ry == N` holds if and only if `ra` is a $`\lambda`$-abstraction `Bind a' b'`, and `hv` never falsely $`\beta`$-reduces a $`\Pi`$-type inside any well-typed application. In the synthetic codomain-substitution call `hv (C T1 u)`, the top-level `ra = hv T1 = Bind A1' B1'` is deliberately a $`\Pi`$-type so that its single outer contraction computes $`\mathrm{nf}(B_1[u/0])`$, after which every recursive call inside $`B_1`$ is an ordinary well-typed application.

### Lemma 3 (Unconditional `CC_ω` $`\lambda`$-Sortability, Raw Collision Disclosure, and Typed-Matcher Injectivity)
1. **Unconditional `CC_ω` $`\lambda`$-sortability:** Unlike strict $`\lambda C`$ (where $`\square`$ has no type above it), in textbook `CC_ω` every sort $`S_j`$ has type $`S_{j+1}`$ and every sort pair $`(S_i, S_m)`$ has a valid product rule ($`0`$ if $`m = 0`$, $`\max(i, m)`$ if $`m \ge 1`$). Hence $`\Gamma \vdash A : S_i`$ and $`\Gamma, x{:}A \vdash b : B`$ unconditionally imply $`\Gamma \vdash (\Pi x{:}A.\,B) : S_r`$, making unconditional `lm` emission 100% sound in textbook `CC_ω`.
2. **Explicit disclosure of raw subject-erasure ambiguity:** Because `Bind` merges $`\lambda`$ and $`\Pi`$, raw untyped subject erasure is **not** globally injective. Direct verification across `D = 0..3` exhibits **`0, 2, 24, 962` distinct ambiguous erasure keys** and **`0, 2, 40, 3,912` non-first subject occurrences** disagreeing with the first subject sharing that erasure key in traversal order. At `D = 1` (reference stage `2`), the two ambiguous erasure keys are $`(\Pi X{:}S_0.\,X : S_0)`$ vs $`(\lambda X{:}S_0.\,X : \Pi X{:}S_0.\,S_0)`$ (`7` leaves each) and $`(\Pi X{:}S_0.\,S_0 : S_1)`$ vs $`(\lambda X{:}S_0.\,S_0 : \Pi X{:}S_0.\,S_1)`$ (`5` leaves each).
3. **Zero typed-pair and type-matcher collisions at all stages $`D \ge 0`$:** Textbook `CC_ω` is functional (every sort has a unique type $`S_i : S_{i+1}`$, and every product rule is a function) and non-cumulative, so well-typed terms have unique $`\beta`$-normal types. In particular, no $`\lambda`$-abstraction has a sort type $`S_k`$ (every $`\lambda`$ has a $`\Pi`$-type) and no $`\Pi`$-type has a $`\Pi`$-type (every $`\Pi`$ has a sort type $`S_k`$). By mutual structural induction over normal forms $`s_1, s_2`$ in a valid context $`\Gamma`$ that are either (a) both well-formed types (possibly of distinct sorts $`S_{k_1}, S_{k_2}`$) or (b) both of a single common normal type $`U`$:
   - Sorts, variables, binders, and applications are disjoint by outer shape and Lemma 1.
   - On a shared `Bind a b`, case (a) forces both to be $`\Pi`$, and case (b) forces both to be $`\Pi`$ if $`U = S_k`$ or both to be $`\lambda`$ if $`U`$ is a $`\Pi`$-type. Domains match by case (a), and bodies match in $`\Gamma, x{:}a`$ by case (a) or (b).
   - On a shared neutral normal-form spine $`v\,e_1\dots e_m`$, the leftmost head variable $`v`$ is uniquely fixed with its context type $`\Gamma(v)`$, which sequentially fixes the common type of each argument $`e_r`$ for case (b).

Therefore, equality testing `eq A1 Tu` on encoded normal-form types in the `App` rule is 100% exact at all stages $`D \ge 0`$ (**`0` type-only collisions** and **`0` typed-pair `(t, T)` collisions**), and every emitted `(t, T)` pair is in **exact multiset bijection** with the textbook `CC_ω` derivation list (verified in `verify.py` for `D = 0, 1, 2, 3`: `1, 6, 79, 6,586` judgments, `0` typed-pair collisions).

### Lemma 4 (One-Stage Shift and Pointwise $`2\times`$ Dominance)
1. **Exact one-stage shift:** Because `ccw-v8-worker.blc` initializes with `r0 = (\x. x)` and `G0 = [(S_0, S_1)]` (invariant under de Bruijn shifting), `nc5-CC_ω v8` stage $`D \ge 0`$ is in exact multiset bijection with **published reference `orig_CC_ω` stage $`d = D + 1`$** (where unshifted reference stage $`d = 0`$ is empty: $`W_{\mathrm{orig}}(0) = C(0) = 0`$).
2. **Pointwise $`2\times`$ leaf dominance:** For every encoded term $`t`$:
   - `Srt k`: $`k + 2 \ge 2 = 2 \cdot 1`$
   - `Var k`: $`k + 4 \ge 4 > 2 \cdot 1`$
   - `Bind a b`: $`L(a) + L(b) + 1 \ge 2 \cdot L_{\mathrm{orig}}(a) + 2 \cdot L_{\mathrm{orig}}(b) + 1 > 2(L_{\mathrm{orig}}(a) + L_{\mathrm{orig}}(b))`$
   - `App u v`: $`L(u) + L(v) \ge 2(L_{\mathrm{orig}}(u) + L_{\mathrm{orig}}(v))`$

Verified stage alignment across `D = 0..3` (matching published reference stages `d = 1..4`):

| `v8` Stage `D` | Ref Stage `d = D+1` | Judgments | `v8` Leaves $`W_{\mathrm{v8}}(D)`$ | Ref $`W_{\mathrm{orig}}(d)`$ | Ref $`C(d)`$ | Distinct Ambiguous Erasure Keys | Non-First Subject Occurrences | Type-Only / Typed-Pair Collisions |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0` | `1` | `1` | `2` | `1` | `1` | `0` | `0` | `0` / `0` |
| `1` | `2` | `6` | `29` | `10` | `7` | `2` | `2` | `0` / `0` |
| `2` | `3` | `79` | `761` | `222` | `97` | `24` | `40` | `0` / `0` |
| `3` | `4` | `6,586` | `115,999` | `31,263` | `5,304` | `962` | `3,912` | `0` / `0` |

Note that the unshifted `CC_ω` and strict CoC enumerators agree at inputs `0` and `1` ($`W_{\mathrm{orig}}(0) = C(0) = 0`$ and $`W_{\mathrm{orig}}(1) = C(1) = 1`$), whereas from stage `2` onward strict CoC embeds with multiplicity and `CC_ω` also emits the next universe axiom, so $`W_{\mathrm{orig}}(n) > C(n)`$ holds strictly for all $`n \ge 2`$. Together with $`W_{\mathrm{v8}}(n) \ge 2 W_{\mathrm{orig}}(n + 1) > W_{\mathrm{orig}}(n)`$ for all $`n \ge 0`$, starting the 16 iterations at input `2` guarantees that `two two two W_v8 two` normalizes to the canonical Church numeral $`C_N`$ satisfying the numeral lower-bound chain:

```math
N = W_{\mathrm{v8}}^{16}(2) > W_{\mathrm{orig}}^{16}(2) > C^{16}(2) > C^{15}(2) > D_{\mathrm{Loader}}^5(99).
```

## 4. Pure-$`\beta`$ Compression, Safe $`\Delta_2`$ Lowering (`base`), Church-Numeral Step Transfer, `DAG-DFS v5`, and C99 Replay

1. **Pure-$`\beta`$ (`eta=False`) equivalence:** `source.blc` (`1,978` bits) is verified pure-$`\beta`$ (`eta=False`) equivalent to the canonical 16-iteration reference `ccw-v8-ref.blc` (`1,526` bits, whose readable strict single-binder listing including the 16-iteration driver is supplied in `textbook.lam`, holding `Y1/Y2` and `two` opaque) in `verify.py`.
2. **Safe $`\Delta_2`$ lowering (`base` mode, `0` unsafe arities):** `CCW-334` compiles `source.blc` using `ops_mode = base` (`d2_v3_reader`: `A=5b, E=138b, N=38b, H=21b, TAIL=13b`). Every combinator lies inside the safe grammar generated by $`K, KI, I, S_1, S_{\mathrm{cur}}`$, guaranteeing zero unsafe arity-$`\ge 2`$ contractions at all steps (`verify.py` confirms `HALT_0` and `0` unsafe arities on `CCw-v8-worker(0..1)` via `strict_run_d2`).
3. **Church numeral $`N`$ to literal TM steps transfer (`>= 4N + 3`, `75N + 76` `D0:0` returns on canonical numerals):** Holding `I` and $`\Delta`$ as rigid symbols $`f, x`$ gives leftmost-outermost $`\Delta_2`$ normalization of `(([[M]] K) f) x` to $`f^N x`$, exposing head $`f`$ at least $`N`$ distinct times. Substituting $`f := I = Q(K, \Delta) = \Delta\,(\Delta\,K)\,\Delta`$ and $`x := \Delta`$ uses the already-factored identity combinator $`Q(K, \Delta)`$: applied to an argument $`v`$, one unary-selector ($`S_1`$) pass produces $`K\,v\,(\Delta\,v)`$ and one $`K`$ pass returns $`v`$. Each genuine combinator contraction takes at least `2` physical Turing machine transitions (so each of the $`N`$ disjoint identity demands takes at least `4` physical transitions), and the bare sentinel $`\Delta`$ halts in `3` transitions (erasing the tape to `0`), giving at least $`4N + 3`$ post-handoff physical steps. Direct literal 51-state C99 evaluation on canonical input numerals $`C_0..C_4`$ under `base` confirms clean `HALT_Z` at `(eval+34, 0)` with `final_ones = 0`, where each increment of $`N`$ adds `50` $`\Delta_2`$ reductions and `75` `D0:0` returns (`75N + 76` total `D0:0` returns: `76, 151, 226, 301, 376` for $`N = 0..4`$). These affine return counts apply to canonical Church numeral inputs $`C_N`$ and do not transfer verbatim to arbitrary $`\beta`$-equivalent programs, whereas the unconditional physical lower bound $`\ge 4N + 3`$ holds for every closed term normalizing to $`C_N`$. Adding the blank-tape handoff step count (`7,637,139,417`) gives $`S(\mathrm{CCW\text{-}334}) \ge 7{,}637{,}139{,}417 + 4 \cdot W_{\mathrm{v8}}^{16}(2) + 3 > W_{\mathrm{v8}}^{16}(2) > W_{\mathrm{orig}}^{16}(2) > C^{16}(2) > C^{15}(2) > D_{\mathrm{Loader}}^5(99)`$.
4. **`DAG-DFS v5` writer (`23` reachable control states after pruning `INC_1`, `1RB`-start):** `best.slp` has `R = 261` rules, zero-run separator detector width `z = 5` (safe because the longest consecutive `0`-run actually scanned by the separator detector is `4`, even though complete DFS leaf paths can contain `5` consecutive `0`s, with actual max left-branch stack depth `15` and max DAG depth `169`), `FWD` mode, dummy final leaf `d = 0`, and `free = 1` bisimulation merge (`(0, 0) = INC_0`, while `(1, 1)` is absent), giving `effR = 260`. Because `best.slp` has zero rules with right child `1`, the unpruned `INC_1` control state (state `270` in the `335`-state table) has only its own `1`-arm carry self-loop as an incoming edge and is unreachable from state `0`. Pruning state `270` and shifting states `> 270` down by `1` yields `23` reachable control states and `writer_states = 260 + 23 = 283`, with `334/334` states reachable from state `0`. The unique writer-to-evaluator edge `(275, 1) -> (1, L, 324 [eval+41])` enters untouched evaluator state `q41(0) -> (0, R, q6 [D0:0])` directly onto `OUTPUT[0]` (`head = 7`, state `289 = eval+6`). All `102/102` transitions of the 51-state `Delta_2_EFB v8 c3` evaluator (`SHA-256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`, `70/70` local windows, `74` rules) are bit-for-bit untouched with unique halt `(317, 0)` and `0` evaluator-to-writer escapes.
5. **C99 blank-tape and post-handoff replay (exact conjugacy from archived `335`-state logs):**
   - Because state `270` is unreachable from state `0`, every run of `CCW-334` from blank tape $`0^\infty`$ is step-for-step conjugate to the pre-pruning `335`-state table via `s -> s` (`s < 270`) and `s -> s - 1` (`s > 270`), with identical step count, head position, and tape contents at every single step. The archived logs `sim_c99_literal.txt` and `sim_block12_132.txt` are preserved intact from the pre-pruning `335`-state run:
   - **Literal 1-step C99 (`sim_full_c99.c` / `sim_c99_literal.txt`):** From blank tape $`0^\infty`$, reaches `EVAL_ENTRY` (`q_eval = 41`, `pos = 6`, step `7,637,139,416`), `HANDOFF_D0` (`state = 290` in the pre-pruning table, conjugate to `state = 289 [eval+6]` in `CCW-334`, `head = 7`, step `7,637,139,417`, `123,488` physical bits, `0` mismatches, `0` debris across visited span `[-169, 123493]`), and `RETURN #1` at step `7,637,139,422` (`post_handoff = 5`, `from_q = 7`, `head = 10`, `0` escapes).
   - **Exact 12-bit-block C99 (`sim_block16_c99.c` / `sim_block12_132.txt`):** Matches `sim_c99_literal.txt` bit-for-bit on `HANDOFF_D0` and `RETURN #1`, extending cleanly to **`RETURN #132`** at step **`2,177,949,087,336`** (`post = 2,170,311,947,919`, `head = -3,462,988`, `0` escapes, `0` premature halts).

Exact recorded metrics and hashes are pinned in `table.json`, `sim_c99_literal.txt`, `sim_block12_132.txt`, and `SHA256SUMS`.
