# Mathematical Soundness & Verification Proof: Strict `CoC` (`> D^5(99)`) Champion (`BB(320)`)

**Author:** maxilism · CC BY 4.0 ([LICENSE](LICENSE))

## 1. Theorem Statement

The 320-state, 2-symbol Turing machine in `table.json` (`COC-320`, `1RB`-start `rows[0][0] == [1, "R", 1]`, binary alphabet `{0, 1}`, unique halt `Z` on symbol `0` at state `303 = eval_offset + 34`) halts on the blank tape $`0^\infty`$ after strictly more than $`D_{\mathrm{Loader}}^5(99)`$ steps:

```math
S(\mathrm{COC\text{-}320}) \ge 1{,}983{,}143{,}601 + 4 \cdot W_{\mathrm{CoC}}^{16}(2) + 3 > W_{\mathrm{CoC}}^{16}(2) > C^{16}(2) > C^{15}(2) > D_{\mathrm{Loader}}^5(99),
```

where $`W_{\mathrm{CoC}}(n) = \delta_{\mathrm{nc5}}(n)`$ is the strict Calculus of Constructions ($`\lambda C`$) bounded-depth term-size growth function of the shifted `nc5` worker and $`C(n) = \delta(n)`$ is the unshifted reference strict CoC growth function. Halting is provable in pure $`\mathrm{ZFC}`$ via standard strong normalization for strict $`\lambda C`$ (Coquand and Huet, Geuvers, Luo).

**State-numbering clarification (`1RB`-start vs execution-order TNF):** The table in `table.json` satisfies the `1RB`-start normalization `rows[0][0] == [1, "R", 1]`, not strict BBChallenge execution-order TNF numbering. Tracing from the blank tape visits states `[0, 1, 246, 247, ...]` (`first_out_of_order = (2, 246)`). State relabeling is purely cosmetic and does not affect the state count or halting behavior.

## 2. Logical Kernel: 100% Strict Calculus of Constructions ($`\lambda C`$)

1. **Audited Reference (`coc-1213-ref.blc`):**
   - `coc-1213-ref.blc` (`1,213` bits) is the sealed closed 16-iteration strict $`\lambda C`$ BLC term (`two two two W_coc two`, where `W_coc` is the `1,181`-bit closed strict $`\lambda C`$ worker whose readable strict single-binder source is supplied in `textbook.lam`, composed with the 16-iteration driver `two two two W_coc two` for comparison) using the Automath $`\lambda = \Pi`$ 5-shape `{Nil, Cons}` AST encoding (`nc5`):
     - `Box` ($`\square`$): $`\mathsf{N}`$ (`Nil`, `1` leaf)
     - `Star` ($`\star`$): $`\mathsf{C}\,\mathsf{N}\,\mathsf{N}`$ (`2` leaves)
     - `Var k`: $`\mathsf{C}\,\mathsf{N}\,(\mathsf{C}\,\mathsf{N}\,(\mathsf{S}^k\,\mathsf{N}))`$ (`k + 3` leaves)
     - `Bind a b` ($`\lambda x{:}a.\,b`$ or $`\Pi x{:}a.\,b`$): $`\mathsf{C}\,(\mathsf{C}\,a\,b)\,\mathsf{N}`$ (`L(a) + L(b) + 1` leaves)
     - `App u v`: $`\mathsf{C}\,u\,v`$ (`L(u) + L(v)` leaves)
   - It uses **100% strict $`\lambda C`$**: PTS sorts $`\{\star, \square\}`$, axiom $`\star : \square`$, and product rules $`\{(\star,\star,\star), (\square,\star,\star), (\star,\square,\square), (\square,\square,\square)\}`$, with zero $`\lambda C^+`$ extension.
   - **All-stages 5-shape disjointness:** Because $`\square`$ (`Nil`) has no type in $`\lambda C`$, neither operand of a well-typed application `App u v = C u v` nor the domain of a binder `Bind a b = C (C a b) N` can ever be $`\square`$. Thus the five `(root, x, y)` signatures (`Nil`, `(N, N)`, `(N, Cons _ _)`, `(Cons _ _, N)`, `(Cons _ _, Cons _ _)`) are pairwise disjoint across all reachable subterms.

2. **Raw Binder-Erasure Collisions and Typed-Matcher Injectivity (All Stages $`n \ge 0`$):**
   - **Explicit raw-collision disclosure:** Unifying $`\lambda`$ and $`\Pi`$ into `Bind` makes raw untyped binder erasure **not** globally injective. A reachable raw collision already occurs at shifted stage $`n = 1`$ (reference stage `2`), where the closed terms $`\lambda X{:}\star.\,X`$ (of type $`\Pi X{:}\star.\,\star`$) and $`\Pi X{:}\star.\,X`$ (of type $`\star`$) erase to the identical `nc5` tree `Bind Star (Var 0)`.
   - **Typed-matcher injectivity:** The generator never compares arbitrary untyped terms. Every equality check `eq A Tu` and every dispatch on `T1` or `t1` operates in a typed position where:
     1. **No $`\lambda`$ has a sort type:** Every $`\lambda x{:}A.\,b`$ has a $`\Pi`$-type $`\Pi x{:}A.\,B`$, which is not $`\beta`$-convertible to $`\star`$ or $`\square`$ by Church-Rosser.
     2. **No $`\Pi`$ has a $`\Pi`$-type:** Every $`\Pi x{:}A.\,B`$ has a sort type in $`\{\star, \square\}`$, which is not $`\beta`$-convertible to any $`\Pi`$-type by Church-Rosser.
     3. **Mutual structural induction (Type Case and Same-Type Case):** Let $`\lfloor e \rfloor`$ denote the `nc5` erasure of a normal term $`e`$ well-typed in a valid context $`\Delta`$. If $`\lfloor e_1 \rfloor = \lfloor e_2 \rfloor`$ and either (Type Case) each $`e_i`$ is $`\square`$ or satisfies $`\Delta \vdash e_i : s_i \in \{\star, \square\}`$, or (Same-Type Case) there is a single normal type $`T`$ with $`\Delta \vdash e_1 : T`$ and $`\Delta \vdash e_2 : T`$, then $`e_1 = e_2`$ with identical $`\lambda`$ and $`\Pi`$ tags at every node. Sorts and variables are fixed by 5-shape disjointness. On a shared `Bind d r`, the Type Case forces both to be $`\Pi`$ by (1), and the Same-Type Case forces both to be $`\Pi`$ when $`T \in \{\star, \square\}`$ by (1) or both to be $`\lambda`$ when $`T`$ is a $`\Pi`$-type by (2). Their domains then match in the Type Case and their bodies match in the extended context $`(\Delta, x{:}D)`$. On a shared `App`, unrolling the neutral normal-form spine gives the same head variable $`v_k`$ with type $`\Delta(k)`$, which sequentially fixes each argument's type for the Same-Type Case.
   - **Substitution and contraction soundness:** Hereditary substitution `h V` acts as the identity on all normal forms. In `h V (C t1 u)`, $`t_1`$ has a $`\Pi`$-type so by (2) it can never be a $`\Pi`$-term, and any `Bind` head is guaranteed to be a $`\lambda`$-abstraction. In the synthetic codomain substitution `h V (C T1 u)`, $`T_1 = \mathsf{Bind}\,A\,B`$ is deliberately a $`\Pi`$-type so its single outer contraction computes $`\mathrm{nf}(B[u/0])`$, after which all recursive calls are ordinary well-typed applications. In neither case can `ra` be `Nil` or `Star`, so both dead `Nil` branches in `app_br` are unreachable at every stage.

3. **Exact One-Stage Shift, Leaf-Count Dominance, and Loader Transfer:**
   - **Raw syntax leaf comparison:** Comparing `nc5` tree leaf counts against the original CoC AST leaf counts (`ast_leaves`):
     - $`\mathrm{leaves}_{\mathrm{nc5}}(\square) = 1 = \mathrm{ast\_leaves}(\square)`$ (equality on `Box`, so strict inequality does not hold on all raw syntax)
     - $`\mathrm{leaves}_{\mathrm{nc5}}(\star) = 2 > 1 = \mathrm{ast\_leaves}(\star)`$ (strict inequality on `Star`)
     - $`\mathrm{leaves}_{\mathrm{nc5}}(\mathsf{Var}\,k) = k + 3 > 1 = \mathrm{ast\_leaves}(\mathsf{Var}\,k)`$
     - $`\mathrm{leaves}_{\mathrm{nc5}}(\mathsf{Bind}\,a\,b) = \mathrm{leaves}_{\mathrm{nc5}}(a) + \mathrm{leaves}_{\mathrm{nc5}}(b) + 1 > \mathrm{ast\_leaves}(a) + \mathrm{ast\_leaves}(b)`$
     - $`\mathrm{leaves}_{\mathrm{nc5}}(\mathsf{App}\,a\,b) = \mathrm{leaves}_{\mathrm{nc5}}(a) + \mathrm{leaves}_{\mathrm{nc5}}(b) \ge \mathrm{ast\_leaves}(a) + \mathrm{ast\_leaves}(b)`$
   - **One-stage shift:** Because `coc-1213-ref.blc` initializes with `r0 = (\x. x)` and `base0 = [(* : \square)]`, worker stage $`n \ge 0`$ emits the exact same multiset of strict $`\lambda C`$ judgments as **reference stage $`n + 1`$** of the unshifted strict CoC generator (where reference stage `0` is empty: $`C(0) = 0`$). Every stage $`n \ge 0`$ of the shifted worker is nonempty and contains the sort axiom $`\star : \square`$, whose subject $`\star`$ gives a strict $`+1`$ excess ($`2 > 1`$) while every other subject satisfies $`\ge`$.
   - **Verified initial values:** Shifted worker stages $`n = 0, 1, 2, 3`$ yield $`W_{\mathrm{CoC}}(0..3) = [2, 19, 303, 17{,}545]`$, aligned to unshifted reference stages $`d = 1, 2, 3, 4`$ of $`C(0..4) = [0, 1, 7, 97, 5{,}304]`$.
   - **Bound transfer:** For every $`n \ge 0`$, $`W_{\mathrm{CoC}}(n) > C(n + 1) > C(n)`$. Writing $`\delta = C`$ and $`\delta_{\mathrm{nc5}} = W_{\mathrm{CoC}}`$, iterating `two two two W_coc two` 16 times from $`C_2`$ yields the canonical Church numeral $`C_N`$ with $`N = \delta_{\mathrm{nc5}}^{16}(2)`$, cleanly transferring the published Loader bound:

```math
D_{\mathrm{Loader}}^5(99) < \delta^{15}(2) < \delta^{16}(2) < \delta_{\mathrm{nc5}}^{16}(2) = W_{\mathrm{CoC}}^{16}(2).
```

4. **Pure-$`\beta`$ (`eta=False`) Compression (`source.blc`):**
   - `source.blc` (`1,310` bits) is obtained from `coc-1213-ref.blc` solely by pure-$`\beta`$ (`eta=False`) let-reassociation, un-letting, and CSE transformations targeted at minimizing the binary Straight-Line Program (SLP) rule count on the `{A, E, N, H}` token stream.
   - `verify.py` verifies exact **pure-$`\beta`$ (`eta=False`) normal-form equality** between `source.blc` and `coc-1213-ref.blc` with fixed-point combinator `Y` (`Y1 = \f.(\x. x x)(\x. f(x x))` and its 1-$`\beta`$-step reduct `Y2 = \f.(\x. f(x x))(\x. f(x x))`) and `two = \f x. f (f x)` held as opaque free variables.

## 3. Safe `Delta_2` Compilation (`0` Unsafe Arities) & Church-Numeral Step Transfer

1. **Zero-Unsafe Arity Invariant:**
   - Every de Bruijn BLC AST node is lowered to the 2-rule combinator calculus $`\Delta_2`$ ($`\Delta\,\Delta\,x\,y \to x`$ for $`K`$, $`\Delta\,(\Delta\,x)\,y\,z \to x\,z\,(y\,z)`$ for $`S_1(x)\,y\,z`$) via the environment-passing compiler in `hybrid1` mode:
     - `A` (`app`): `S_1(f) g = Δ (Δ f) g` (`11010`, `5` bits)
     - `E` (`abs`): `abs_r b = \e x. b (\f. f x e)` (`138` bits)
     - `H` (`var 0`): `S_1(I) (K K)` (`21` bits)
     - `N` (`var +1`): open template `S_1(I) (K (K a))` (`22` bits, sharing an 18-bit prefix with `H`)
     - `TAIL`: `K I Δ` (`13` bits), applying the compiled closed Church numeral to dummy environment `K`, identity `I`, and halt sentinel $`\Delta`$ (`0`).
   - Every combinator is constructed strictly inside the safe grammar generated by $`K = \Delta\,\Delta`$, $`KI = \Delta\,(\Delta\,K)`$, $`I = KI\,\Delta`$, $`S_1(u) = \Delta\,(\Delta\,u)`$, and $`S_{\mathrm{cur}} = S_1(K\,\Delta)\,\Delta`$. Under leftmost-outermost $`\Delta_2`$ reduction, $`\Delta`$ in head position only ever discriminates on arity-0 ($`\Delta`$) or arity-1 ($`\Delta\,u`$) arguments, so **zero unsafe arity-$`\ge 2`$ contractions** can ever occur at any step.
   - `verify.py` verifies `HALT_0` with `0` unsafe arities on `C_0..C_3` via `strict_run_d2`.

2. **Church Numeral $`N`$ to Literal TM Steps Transfer (`>= 4N + 3`, `69N + 76` `D0:0` Returns on Canonical Numerals):**
   - When a closed BLC term $`M`$ normalizes to the canonical Church numeral $`C_N = \lambda f.\,\lambda x.\,f^N x`$, holding `I` and $`\Delta`$ as rigid symbols $`f, x`$ gives leftmost-outermost $`\Delta_2`$ normalization of `(([[M]] K) f) x` to $`f^N x`$, exposing head $`f`$ at least $`N`$ distinct times.
   - Substituting $`f := I = Q(K, \Delta) = \Delta\,(\Delta\,K)\,\Delta`$ and $`x := \Delta`$ uses the already-factored identity combinator $`Q(K, \Delta)`$. Applied to an argument $`v`$, one unary-selector ($`S_1`$) pass produces $`K\,v\,(\Delta\,v)`$ and one $`K`$ pass returns $`v`$. Each genuine combinator contraction takes at least `2` physical Turing machine transitions (so each of the $`N`$ disjoint identity demands takes at least `4` physical transitions), and the bare sentinel $`\Delta`$ halts in `3` transitions (erasing the tape to `0`), giving at least $`4N + 3`$ post-handoff physical steps.
   - Direct literal 51-state C99 evaluation on canonical input numerals $`C_0..C_4`$ under `hybrid1` confirms clean `HALT_Z` at `(eval+34, 0)` with `final_ones = 0`, where each increment of $`N`$ adds `46` $`\Delta_2`$ reductions and `69` `D0:0` returns (`69N + 76` total `D0:0` returns: `76, 145, 214, 283, 352` for $`N = 0..4`$). Note that these affine return counts apply to canonical Church numeral inputs $`C_N`$ and do not transfer verbatim to arbitrary $`\beta`$-equivalent programs, whereas the unconditional physical lower bound $`\ge 4N + 3`$ holds for every closed term normalizing to $`C_N`$.
   - Adding the blank-tape handoff step count (`1,983,143,601`) gives the unconditional bound $`S(\mathrm{COC\text{-}320}) \ge 1{,}983{,}143{,}601 + 4 \cdot W_{\mathrm{CoC}}^{16}(2) + 3 > W_{\mathrm{CoC}}^{16}(2) > C^{16}(2) > C^{15}(2) > D_{\mathrm{Loader}}^5(99)`$.

## 4. `DAG-DFS v5` Writer Architecture (`2*z + 14` Raw Control States, `1RB`-Start)

The physical tape payload `want_2bit` encodes each bit $`b \in \{0, 1\}`$ of the stripped Polish $`\Delta_2`$ word as a 2-bit `Delta_2_EFB v8 c3` cell (`0 -> 10`, `1 -> 11`). `DAG-DFS v5` synthesizes `want_2bit` from the blank tape $`0^\infty`$ using a canonical binary SLP of `R` rules and zero-run separator detector width `z` (strictly exceeding the longest consecutive `0`-run actually scanned on the DFS-path stack).

For `COC-320`:
- `R = 246` SLP rules (`best.slp`), zero-run separator width `z = 5` (safe because the longest consecutive `0`-run actually scanned by the separator detector is `4`, even though complete DFS leaf paths can contain `5` consecutive `0`s, with actual max left-branch stack depth `10` and max DAG depth `133`), `FWD` mode, dummy final leaf `d = 1`.
- Raw control overhead is **`2*z + 14 = 24` states** before free bisimulation merges.
- **Exact `1RB`-start at zero cost:** In `FWD v5`, `INIT(0) -> (1, R, SL_GAP)` writes the sentinel `1` at cell `0`, steps `R` onto `GAP[0] = 0`, and `SL_GAP` bounces left across the sentinel directly into `N_root`.
- **Exact bisimulation merging (up to `-2` states):** Rule nodes `N_{(0,0)}` and `N_{(1,1)}` are transition-by-transition identical to `INC_0` and `INC_1` respectively and merge automatically (`effR = R - free`, `writer_states = effR + 2*z + 14 = R - free + 2*z + 14`, reaching `R + 2*z + 12` only when `free = 2`). In `COC-320`, `(0, 0)` appears in `best.slp` while `(1, 1)` does not (`free = 1`), giving `effR = 245` and `writer_states = 245 + 24 = 269`.
- **Free gap & zero-debris evaluator reuse:** Appending dummy leaf `d = 1` lets `Z5_1(1)` jump to `FIN_ER` to erase the temporary carry `1` and return via `Z0_0`. On arrival back at the boundary in `Z5_0(1)`, all `62,900` output bits are written cleanly with zero debris, and the unique writer-to-evaluator transition `(252, 1) -> (1, L, 310 [eval+41])` reuses the untouched evaluator state `q41(0) -> (0, R, q6 [D0:0])` to land directly on `OUTPUT[0]` (`head = 7`) in `D0:0` (`state = 275`).
- All `102/102` transitions of the 51-state `Delta_2_EFB v8 c3` evaluator (`SHA-256 = 480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a`, `70/70` local windows, `74` rules) remain **100% bit-for-bit untouched**, and no evaluator state ever transitions back into the writer (`0` escapes).

## 5. C99 Blank-Tape and Post-Handoff Verification

Two independent C99 simulators verify `table.tbl` directly from the blank tape $`0^\infty`$ (`q0`, `head = 0`):

1. **Literal 1-step-at-a-time C99 (`sim_full_c99.c` / `sim_c99_literal.txt`):**
   - `EVAL_ENTRY`: step `1,983,143,600`, `q_eval = 41`, `pos = 6`.
   - `HANDOFF_D0`: step `1,983,143,601`, `state = 275` (`eval+6`), `head = 7`, `62,900` physical bits, `0` mismatches against `want_2bit.txt`, `0` debris outside `[7, 62906]` across the full visited span `[-133, 62905]`.
   - Post-handoff literal `K`/`S` returns: `RETURN #1` at step `1,983,143,606` (`post_handoff = 5`, `from_q = 7`, `head = 10`) through `RETURN #10` at step `28,909,805,995` (`post_handoff = 26,926,662,394`, `from_q = 41`, `head = -185,463`, `q41 = 6`, `q7 = 4`, `0` escapes).
2. **Exact 12-bit-block precomputed-table C99 (`sim_block16_c99.c` / `sim_block12_132.txt`):**
   - Bit-for-bit identical to `sim_c99_literal.txt` on `HANDOFF_D0` and all overlapping checkpoints (`RETURN #1`, `RETURN #10`), extending cleanly to **`RETURN #132`** at step **`609,714,481,489`** (`post = 607,731,337,888`, `head = -1,954,833`, `0` escapes, `0` premature halts).

Exact recorded metrics and hashes are pinned in `table.json`, `sim_c99_literal.txt`, `sim_block12_132.txt`, and `SHA256SUMS`.
