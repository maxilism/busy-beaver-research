# Audit Walkthrough: Pure BLC `Con(ZF(j) + DC + Reinhardt)` (`2,638` Bits) and `Con(ZF + Berkeley)` (`3,786` Bits)

*maxilism · CC BY 4.0*

**Attribution:** The `Con(T)` shortest-undecidable-BLC-term problem and the Binary Lambda Calculus (BLC) wire format and pinned `Lambda.lhs` single-binder grammar are due to **John Tromp**. The reduction from `ZF(j) + DC + Reinhardt` to `Con(ZFC + I_0)` is Theorem 2.2 (G. Goldberg) in J. Bagaria, P. Koellner, and W. H. Woodin (*Large Cardinals Beyond Choice*, Bull. Symbolic Logic, 2019).

This document separates both large-cardinal consistency terms into three auditable layers: mathematical specification (`.textbook.lam`), pure-$`\beta`$ compression (`.textbook.lam` $`\leftrightarrow`$ `.blc`), and bit-for-bit encoding (`.lam` $`\to`$ `.blc`) with adversarial checks.

---

## Release Manifest

Each deliverable is a closed pure BLC term normalizing under standard normal-order pure $`\beta`$-reduction to $`I = \lambda z.\, z`$ **if and only if** its literal encoded target theory proves $`\bot`$ (`ZF(j) + DC_chain + Reinhardt` for `con-reinhardt-dc-2638.blc`, and `ZF + Berk` for `con-berkeley-3786.blc`, where `Berk` is the set-witnessed proto-Berkeley axiom in Section 1.2).

| Deliverable | Target Theory | Opaque Basis | Bits | Nodes | `.lam` Lines | `.textbook.lam` | On-Disk SHA-256 (`.blc`) |
|---|---|---|---:|---:|---:|---:|---|
| `con-reinhardt-dc-2638.blc` | `ZF(j) + DC_chain + Reinhardt` | `[M]` (+ std-`Y`) | **2,638** | 900 | 255 | 4,039b (848n) | `9e6629ed7e7b58ff2cc86742ca0c0991d5ecbd65ce4669c34fcbe018f315f46c` |
| `con-berkeley-3786.blc` | `ZF + Berk` (set-witnessed proto-Berkeley) | `[M]` (+ std-`Y`) | **3,786** | 1,082 | 414 | 5,544b (1,039n) | `ca536b6c388375def40bced9c9fc78a4816f2721ff2b5e96133ba52c4efc3d83` |

---

## Layer 1: Mathematical Specification (`.textbook.lam`)

### 1.1 `ZF(j) + DC_chain + Reinhardt` (`con-reinhardt-dc-2638.blc`)

Work in first-order logic without equality over dual membership $`E(u, z) \equiv (z \in u)`$ and one unary function symbol $`j`$. The axiomatization loads four closed base axioms plus two schemas:
1. **`Ext` (5 `All`s):** $`\forall x\,\forall y.\, (x \subseteq y \to y \subseteq x \to \forall c.\, (x \in c \to y \in c))`$.
2. **`Fnd` (4 `All`s):** $`\forall x.\, (x \neq \emptyset \to \exists y \in x.\, \forall z \in y.\, z \notin x)`$, encoded via `NE u f = Im (BN u f) (BN u (E u))`.
3. **`DC_chain` (16 `All`s, 69 `Im`/`Bot`/`All` nodes, 77 raw `Nand`/`Ng`/`All`/`In` nodes, mathematically equivalent to the 64-node formulation):**

```math
\forall T_0.\; \Big(\forall C \subseteq T_0.\, \big(\forall x, y \in C.\, \neg(y \subseteq x) \to x \subseteq y\big) \to \big(C \neq \emptyset \to \exists x \in C.\, \forall y \in C.\, y \subseteq x\big)\Big) \;\to\; \big(T_0 \neq \emptyset \to \exists x \in T_0.\, \forall y \in T_0.\, (x \subseteq y \to y \subseteq x)\big).
```

   - *Equivalence with `DC` over `ZF`:* `ZF + DC` proves `DC_chain` by applying `DC` to $`(T_0, \subsetneq)`$ to obtain an $`\omega`$-chain $`C = \{f(n) : n \in \omega\} \subseteq T_0`$ with no $`\subseteq`$-maximum. Conversely, given nonempty $`A`$ and total $`R \subseteq A^2`$, taking $`T_0 \subseteq \mathcal{P}(\omega \times A)`$ to be all nonempty finite $`R`$-paths (where $`\subseteq`$ equals prefix extension) yields a nonempty $`\subseteq`$-chain $`C \subseteq T_0`$ with no $`\subseteq`$-maximum, whose union $`f = \bigcup C : \omega \to A`$ is an infinite $`R`$-sequence using zero extra Choice. Note this is strictly weaker than Zorn's Lemma (it requires a maximum inside $`C`$, not an upper bound in $`T_0`$).
   - *Class `DC(j)` and strength:* In `ZF(j) + Ext + Fnd + ZF-1(j)`, Scott's trick constructs the minimal-rank closure $`A = \bigcup_{n < \omega} A_n`$ of any total $`j`$-definable class relation without Choice, reducing Class `DC(j)` to set-theoretic `DC`. By Bagaria, Koellner, and Woodin (2019, Theorem 2.2), `ZF(j) + DC + Reinhardt` proves $`\mathrm{Con}(\mathrm{ZFC} + I_0)`$.
   - *Explicit metatheoretic caveat:* Halting of `con-reinhardt-dc-2638.blc` implies `ZF(j) + DC + Reinhardt` $`\vdash \bot`$, whereas **non-halting** rests on the stronger consistency assumption $`\mathrm{Con}(\mathrm{ZF}(j) + \mathrm{DC} + \mathrm{Reinhardt})`$ and not on $`\mathrm{Con}(\mathrm{ZFC} + I_0)`$ alone.
4. **`j-Nontriv` (3 `All`s, asserted on RHS `F`):** $`\neg\forall x.\, (x \subseteq j(x) \land j(x) \subseteq x)`$, i.e., $`\exists x.\, j(x) \neq x`$.
5. **`j-Elem` over pure-$`\{\in\}`$ `gf E (\x. x)`:** $`\forall \vec{e}.\, (\phi(\vec{e}) \to \phi(j(\vec{e})))`$ for every pure-$`\{\in\}`$ formula $`\phi`$.
6. **`ZF-1(j)` over full `gf E j`:** Single-schema Separation + Collection + Power Set + Union + Pairing + Infinity over all $`\{\in, j\}`$-formulas.

**Why `Ext + Fnd + ZF-1(j)` cannot be replaced by `Hull_0`:** Unlike `BBλ(ZFC)` (which only realizes finite sets $`V_\omega`$), choiceless `ZF(j)` requires literal raw Separation $`\{z \in A : \theta(z)\}`$ on arbitrary uncountable sets $`A`$ of pairwise-disjoint singletons. A single seed $`d`$ in `Hull_0` cannot chain uncountably many disjoint singletons without injecting a junk superset or invoking Choice, whereas `ZF-1(j)` seeds over all subsets $`u \subseteq a`$ and directly yields full choiceless `ZF(j)` when paired with `Ext + Fnd`.

### 1.2 `ZF + Berk` (Set-Witnessed Proto-Berkeley, `con-berkeley-3786.blc`)

Work in pure first-order logic over dual membership $`E(u, z) \equiv (z \in u)`$. The theory loads `Ext` (5 `All`s), `Fnd` (4 `All`s), the closed set-witnessed proto-Berkeley sentence `Berk`, and `ZF-1` over `gf E`:
- **`Berk` semantics (set-witnessed proto-Berkeley):** `Berk` asserts $`\exists x_0.\, \forall \mathrm{Trans}\, M \ni x_0.\, \exists j : M \prec M.\, \exists x_3 \in x_0.\, j(x_3) \neq x_3`$, omitting `Ord(x_0)` and $`\forall \alpha < x_0.\, \alpha < \operatorname{crit}(j)`$. It is directly provable in `ZF + Berkeley` (so soundness holds under $`\mathrm{Con}(\mathrm{ZF} + \mathrm{Berkeley})`$), and by rank induction in `ZF` it proves the existence of a proto-rank-Berkeley cardinal $`\operatorname{rank}(x_0)`$ (refuting `AC` and far exceeding `ZFC + I_0` and `ZF + super-Reinhardt`).
- **`Berk` structure and exact equivalence:** Direct decoding of `Berk` from `con-berkeley-3786.textbook.lam` yields **167 `All`s**, **1,090** raw `Nand`/`Ng`/`All`/`In` nodes, and **1,256** `Im`/`Bot`/`All` nodes. The 72-node difference from the 1,328-node reference sentence (`SHA-256 = 4b83bfdc0e7cc29f6acef64d3cbe63ab1a31fbc6b2aa29a52c678ab93562f82b`) comes solely from `SI u f = Ng (BN u f)` stripping 18 redundant `¬¬` pairs ($`18 \times 4 = 72`$) relative to `Ex (\z. An (E u z) (f z))`. Restoring `Ex (\z. An ...)` on the verbatim `.textbook.lam` block produces exact 1,328 nodes and exact SHA-256 `4b83bfdc...`, and both normalize to identical canonical NNF ASTs.
- *Explicit metatheoretic caveat:* `con-berkeley-3786.blc` normalizes to $`I`$ if and only if `ZF + Berk` proves $`\bot`$. Non-halting therefore rests on $`\mathrm{Con}(\mathrm{ZF} + \mathrm{Berk})`$ (which follows from $`\mathrm{Con}(\mathrm{ZF} + \mathrm{Berkeley})`$), without claiming a raw reverse equivalence between `ZF + Berk` and full `Ord`-Berkeley.

### 1.3 Injective Herbrand-Term `M_D` In-Bounds Lemma (`M_0 = 2^{512}`)

Because closed axioms (`Ext`, `Fnd`, `DC_chain`, `j-Nontriv`, `Berk`) are loaded at stage $`D = 0`$ ($`F_0 = 2`$), using `fl fl fl` ($`M_0 = 16`$) would overflow on off-path `Nand-L` branches at $`D = 0`$. Both terms instead define `f2 = fl fl` and `Mm = f2 f2 f2` $`= (F_D^{F_D})^{(F_D^{F_D})^{(F_D^{F_D})}}`$, raising $`M_0`$ from $`16`$ to **$`4^{4^4} = 2^{512}`$** (and $`M_1 = 2^{2^{2051}}`$, $`M_2 = 2^{2^{2^{2059}+11}}`$).

- **`con-reinhardt-dc-2638.blc` (unary function symbol $`j`$):** Each `step` expands `ts` by applying `j` to every active term, so along any branch after $`F_D`$ steps, the total count of distinct symbolic Herbrand terms $`j^k(i)`$ ($`0 \le i < U_{F_D}`$, $`0 \le k \le F_D + D + 1`$) satisfies the exact injective bound:

```math
N_{\mathrm{terms}} \;\le\; (F_D + D + 2)\, U_{F_D}, \qquad U_{t+1} \le (B_D + 2)\, U_t^2.
```

  Because the language has no primitive `=`, any infinite model $`\mathcal{M} = (A, R, J)`$ embeds all $`N_{\mathrm{terms}}`$ symbolic terms injectively into $`\{0, \dots, M_D - 1\}`$ with exact $`\mathcal{M}`$-truth values provided $`N_{\mathrm{terms}} < M_D`$. At $`D = 0`$ ($`B_0 = 16`$, $`F_0 = 2`$): exact $`U_0 = 3`$ gives $`U_2 = 472{,}392`$ and $`N_{\mathrm{terms}} \le 4 \cdot U_2 = 1{,}889{,}568 \approx 2^{20.85} \ll 2^{512} = M_0`$ (**`491.2`-bit margin**), while conservative $`U_0 = 4`$ (counting all 4 axioms) still gives $`\log_2 N_{\mathrm{terms}} \le 22.51 \ll 512`$ (**`489.5`-bit margin**). At $`D = 1`$, $`\log_2 N_{\mathrm{terms}} \le 97.36 \ll 2^{2051}`$. At $`D \ge 2`$, $`2^{F_D} \ll f_2^{f_2}`$.
- **`con-berkeley-3786.blc` (pure $`\in`$):** With decoded $`B_0 = 167`$ `All`s, $`U_0 = 3`$, $`F_0 = 2`$, the off-path recurrence $`U_{t+1} \le (B_D + 1) U_t^2`$ yields $`U_2 = 384{,}072{,}192 \approx 2^{28.52} \ll 2^{512} = M_0`$ (**`483.5`-bit margin**), and $`n_{\max} \ll M_D`$ for all $`D \ge 0`$.

---

## Layer 2: Compression and Machine-Checked Pure-$`\beta`$ Equivalence

Key architectural and pure-$`\beta`$ rewrites separating `.textbook.lam` from `.blc` (cutting `4,039b` $`\to`$ `2,638b` on `Reinhardt+DC` and `5,544b` $`\to`$ `3,786b` on `Berkeley`):

1. **Unified `gf E (\x. x)` Purity Factoring (`Reinhardt+DC`):** Eliminates separate `gf0` (pure-$`\in`$) and `gfs` ($`\{\in, j\}`$) generators. Evaluating the single generator `gf` at `j := \x. x` (identity) produces exclusively pure-$`\{\in\}`$ formulas (`|gf_0..4| = [0, 0, 0, 1, 11]`, zero `j`-leaks, zero inner bound-`j` occurrences), while `j-Elem` applies the real `j` strictly to free variables via `phi (\i. j (e i))`.
2. **`NE` Helper and `F F F` Initialization (`Reinhardt+DC`):** Defining `NE u f = Im (BN u f) (BN u (E u))` shares empty-set negation across `Fnd` and `DC_chain`. Starting the tableau state at `(al, ts, n) = (F, F, F)` relies on `j-Nontriv F` executing `All-R` before `step`, allocating constant `0` and seeding `ts = [0]`, `n = 1` with zero explicit `sc F` initializer.
3. **Zero-Cost `M_0 = 2^{512}` Sharing:** Because `f2 = fl fl` is already computed for the recursive loop call, `Mm = f2 f2 f2` boosts $`M_0`$ to $`2^{512}`$ at $`\le 0`$ extra bits.
4. **Hoisted Bounded Quantifiers (`Berkeley`) and Pure-$`\beta`$ Optimization:** Hoisting `B1 = BA x1`, `B3 = BA x3`, `B4 = BA x4` inside `Berk`, plus let-hoisting, argument permutation, continuation-passing, and shared subterm factoring, produce the final `.blc` bitstrings.

**Machine-checked pure-$`\beta`$ verification (`eta = False`):** Both deliverables normalize identically to their `.textbook.lam` and to standard-`Y` rewrites with `M = \x. x x` held opaque.

---

## Layer 3: Bit-for-Bit Encoding (`.lam` $`\to`$ `.blc`) and Independent Audit Checklist

### 3.1 Encoding Invariants

- Both `.blc` files are closed, prefix-free, pure ASCII `{0,1}` with **zero trailing newline** (`wc -c` equals exact bit length, and raw on-disk `sha256sum` matches the manifest).
- Both `.lam` files are multi-line (`255` and `414` lines), strict single-binder syntax (`\a.\b.`), compiling bit-for-bit to `.blc` with **zero hidden $`\beta`$-steps**.

### 3.2 One-Command Audit Instructions

Run the full 6-gate package verifier from the parent directory (`coc-1193-zfc-1385-2340-milestones/`, Python 3.10+, standard library only):

```sh
ulimit -v 2097152 && python3 -IB ../verify_all.py
```

Or run an isolated core check on this directory using `../blc_tools.py`:

```sh
ulimit -v 2097152 && PYTHONPATH=.. python3 -B -c '
import hashlib, pathlib
from blc_tools import compile_pinned_ait, parse_bits, check_beta_equiv_open
M = compile_pinned_ait(r"\x. x x")[0]
for s, b, h in [
    ("con-reinhardt-dc-2638", 2638, "9e6629ed7e7b58ff2cc86742ca0c0991d5ecbd65ce4669c34fcbe018f315f46c"),
    ("con-berkeley-3786", 3786, "ca536b6c388375def40bced9c9fc78a4816f2721ff2b5e96133ba52c4efc3d83"),
]:
    raw = pathlib.Path(f"{s}.blc").read_bytes()
    assert len(raw) == b and hashlib.sha256(raw).hexdigest() == h
    blc = parse_bits(raw.decode("ascii"))
    _, lam_bits = compile_pinned_ait(pathlib.Path(f"{s}.lam").read_text("ascii"))
    assert lam_bits == raw.decode("ascii")
    tb_src = pathlib.Path(f"{s}.textbook.lam").read_text("ascii")
    tb, _ = compile_pinned_ait(tb_src)
    assert check_beta_equiv_open(tb, blc, [M])
    tb_y, _ = compile_pinned_ait(tb_src.replace("let M = \\x. x x in\nlet Y = \\f. M (\\x. f (x x)) in\n", "let Y = \\f. (\\x. x x) (\\x. f (x x)) in\n", 1))
    assert check_beta_equiv_open(tb_y, blc, [M])
print("ALL REINHARDT-DC & BERKELEY CORE CHECKS PASSED")
'
```

### 3.3 Primary Attack Surfaces for Independent Auditors

| Attack Surface | Concrete Failure Mode to Test | Exact Verification Criterion |
|---|---|---|
| `j`-leak in `j-Elem` or missing `j` in `ZF-1(j)` | `gf E (\x. x)` accidentally inserting `j` into `j-Elem` (rendering elementarity inconsistent by Kunen/Suzuki) or `gf E j` omitting `j`-terms from `ZF-1(j)` | Symbolically decode `gf E (\x. x)` and `gf E j` directly from `.textbook.lam` across `D = 0..4`. Verify `0` `j`-occurrences in `gf E I`, `j` applied only to free vars in `j-Elem`, and genuine `j`-formulas (`5/11` at `D = 4`) in `ZF-1(j)`. |
| `DC_chain` faithfulness and Zorn confusion | `DC_chain` accidentally asserting Zorn's Lemma (inconsistent with Reinhardt via Kunen) or failing to imply `DC` | Decode all 16 `All`s (69 `Im`/`Bot`/`All` nodes) directly from `.textbook.lam`. Check on all 16 subsets of $`V_4`$ and confirm maximal-in-$`C`$ (not upper-bound-in-$`T_0`$) clause, and verify both directions of `ZF + DC <=> ZF + DC_chain`. |
| Berkeley sentence NNF identity and polarity | Inverted sign on `Berk` (`Berk F` instead of `Berk T`) or altered quantifier nesting inside the 167-`All` sentence | Verify positive polarity `Ext T (Fnd T (Berk T ...))`. Decode `Berk` directly from `.textbook.lam` (`167` `All`s, `1,090` raw nodes, `1,256` `Im`/`Bot`/`All`), verify NNF identity to the 1,328-node reference sentence (`SHA-256 = 4b83bfdc...`), and verify non-collapse on `{∅}` at `fuel = 2`. |
| Injective Herbrand-term `M_0 = 2^{512}` margin | Off-path `Nand-L` branch exceeding $`M_D`$, or `step`'s `j`-applications creating more Herbrand terms than $`M_D`$ | Check $`N_{\mathrm{terms}} \le (F_D + D + 2) U_{F_D}`$: at $`D = 0`$, $`\log_2 N_{\mathrm{terms}} \le 20.85 \ll 512`$ (`491.2`-bit margin) for `Reinhardt+DC` and $`\log_2 n_{\max} \le 28.52 \ll 512`$ (`483.5`-bit margin) for `Berkeley`. Test unbounded infinite-only `(ℕ, <, j=succ)` and `(ℕ, <)` at `fuel = 2` returning `F`. |
| `F F F` initialization order (`Reinhardt+DC`) | Evaluating `step` with empty `ts = []` before `j-Nontriv F` allocates constant `0` | Trace `Ext T (Fnd T (DC T (j-Nontriv F (...)))) F F F`: `Ext`, `Fnd`, `DC` only prepend to `al`, then `j-Nontriv F` runs `All-R`, setting `ts = [0]`, `n = 1` before `step`. |
