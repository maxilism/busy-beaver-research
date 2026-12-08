# Binary lambda terms for Loader's number and a larger diagonal

maxilism

The closed [1,508-bit BLC term](coc-1508.blc) has a full β-normal form strictly larger than Loader's number $D^5(99)$. It uses **289 fewer input bits** than the 1,797-bit construction listed in the binary lambda calculus table. Its exact named source [coc-1508.lam](coc-1508.lam) compiles directly to [coc-1508.blc](coc-1508.blc) bit for bit with zero intermediate β-reductions. The companion [1,542-bit term](coc-1542.blc) wraps the identical 1,472-bit worker in a larger iteration clock and exceeds $`\delta(2\uparrow\uparrow\uparrow 5)`$. [Published table, revision 10042](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=10042) · [1,797-bit program](https://codegolf.stackexchange.com/questions/176966/golf-a-number-bigger-than-loaders-number/274634#274634)

| Closed BLC file | Input bits | Outer driver | Iterations of $\delta$ from 2 | Exact normal-form size (BLC bits) | SHA-256 of bitstream |
|---|---:|---|---|---|----|
| [coc-1508.blc](coc-1508.blc) | 1,508 | 36 bits | 16 | $5\delta^{16}(2)+6$ | `45e706ee6e993599...9f32dbf` |
| [coc-1542.blc](coc-1542.blc) | 1,542 | 70 bits | $`B = g^4(2) \ge 2^{2\uparrow\uparrow\uparrow 5}`$ | $5\delta^B(2)+6$ | `83a15679b02e3ac2...45c2dad` |

Each `.blc` file uses Tromp's standard one-based binary lambda calculus. An abstraction encodes as `00`, an application as `01`, and a de Bruijn variable at one-based index $k$ as $k$ ones followed by a zero. The trailing newline in the text file is file framing only and is stripped before hashing. The $BB_\lambda$ score is the bit length of the full β-normal form of a closed term.

## Exact construction and bit breakdown

The named listing [coc-1508.lam](coc-1508.lam) uses standard curried abstraction `\x.\y. e`, left-associated application `e1 e2`, and `let x = e1 in e2` as literal syntactic sugar for `(\x. e2) e1` (adding 4 BLC bits for `01 00`). No macro expansion or β-simplification occurs between `coc-1508.lam` and `coc-1508.blc`.

The shared 1,472-bit worker `worker` maps a Church numeral $`C_n = \lambda f\,x.\,f^n(x)`$ to $`C_{\delta(n)}`$. Inside the worker, booleans, naturals, and Calculus of Constructions (CoC) syntax use Scott encodings, and typing contexts use right folds.

| Object | Scott / fold encoding | Notes |
|---|---|---|
| Booleans | `true = \x.\y. x`, `false = \x.\y. y` | Used by `eq` for branch selection |
| Naturals | `0 = \s.\z. z`, `S n = \s.\z. s n` | Used for leaf indices and node tags |
| CoC leaf | `Leaf k = \l.\nd. l k` | `k = 0` is $\Box$, `k = 1` is $\star$, `k = n + 2` is de Bruijn `Var n` |
| CoC node | `Node a b g = \l.\nd. nd a b g` | `g = 0` is `App`, `g = 1` is `Lam`, `g = 2` is `Pi` |
| Context $\Gamma$ | `\c.\w. c v1 T1 (... (c vk Tk w))` | Right fold over `(term, type)` pairs |

Two local bit savings explain the 1,472-bit worker size relative to the 1,513-bit reference [coc-source.json](../../bb-x-2/diagonal-milestones/coc-source.json). First, `Y` uses Tromp's 25-bit fixed-point combinator `\f. (\x. x x) (\x. f (x x))` in place of Curry's 30-bit form. Second, the shifted-variable constructor `vs = \j. V (S j)` is hoisted once above hereditary substitution `h` and shared with context shifting `sh = h vs`, while `h` hoists `h_lift` and `hf` and `derive` reuses the fact that `Leaf 0` ($\Box$) and Scott `1` are α-identical (`\l.\nd. l (\s.\z. z)`), writing `Star` as `Leaf box`.

| Component in `coc-1508.lam` | Role | BLC bits |
|---|---|---:|
| Outer driver | `let two = \f.\x. f (f x) in two two two worker two` (`C_2` = 16, framing = 20) | 36 |
| `Y` | `\f. (\x. x x) (\x. f (x x))` (Tromp fixed-point combinator) | 25 |
| `eq` | `eq_nat` (64) + `eq_term` (170) + `let` (4) | 238 |
| `V` | `\n.\l.\nd. l (S (S n))` (variable leaf constructor) | 37 |
| `vs` | `\j. V (S j)` (hoisted shifted-variable constructor) | 20 |
| `h` | Hereditary normalizing substitution `h f t` (matches `c_hsub`) | 342 |
| `derive` | Strict CoC stage step `\r.\G.\c. ...` (axiom, context, `Pi`, `Lam`, `App`) | 684 |
| `leaves` | `\t.\_. Y (\s.\u. u (\_. f) (\a.\b.\_.\z. s a (s b z))) t` (leaf counter) | 77 |
| Worker framing and constants | `let Y` (4), `\D.\f.` (4), 4 apps (8), `D` (3), `r0` (8), `empty_ctx` (6), 4 `let`s (16) | 49 |
| **Total `coc-1508.blc`** | **Exact bit-for-bit match** (`36 + 1,472`) | **1,508** |

For `coc-1508.blc`, beta reduction of the outer driver with `worker` held inert gives $`C_2\,C_2\,C_2\,\text{worker}\,C_2 =_\beta C_4\,C_2\,\text{worker}\,C_2 =_\beta C_{16}\,\text{worker}\,C_2 =_\beta \text{worker}^{16}(C_2)`$. For `coc-1542.blc`, the term is `(clock worker) C_2`, where `clock = (\c. c c (\n. n (\a. a a) n) c) C_2` costs 50 bits, the two outer applications cost 4 bits, and the trailing `C_2` costs 16 bits (`70 + 1,472 = 1,542` bits). Setting $u(a)=a^a$ and $g(n)=u^n(n)$, the clock reduces to $`F^4(C_2) =_\beta C_B`$ with $B = g^4(2)$.

## Strict CoC enumerator and stages 0 through 3

The stage operator `derive` implements the strict Church-style Calculus of Constructions ($\lambda C$), with sorts $\star$ and $\Box$, axiom $\star : \Box$, and all four PTS product rules $`\{(\star,\star), (\Box,\star), (\Box,\Box), (\star,\Box)\}`$ (no $\Box : \Box$, and no abstraction whose codomain is $\Box$). At stage 0 in context $\Gamma$, `r0` emits the empty list. At stage $n+1$, `derive` emits the axiom $\star : \Box$, every context entry in $\Gamma$, and for each stage-$`n`$ judgment $`(t_1 : T_1)`$ in $\Gamma$:

- If $`T_1 \in \{\star, \Box\}`$, it shifts $\Gamma$ and recurses at stage $n$ in the extended context $`(v_0 : \mathrm{sh}(t_1)), \mathrm{sh}(\Gamma)`$. For each returned $`(t_2 : T_2)`$, it emits $`\Pi t_1.t_2 : \Box`$ when $T_2 = \Box$, both $`\Pi t_1.t_2 : \star`$ and $`\lambda t_1.t_2 : \Pi t_1.\star`$ when $T_2 = \star$, and $`\lambda t_1.t_2 : \Pi t_1.T_2`$ otherwise.
- If $T_1 = \Pi A. B$, it scans every stage-$`n`$ judgment $(u : T_u)$ in $\Gamma$. Whenever $A = T_u$, it emits the hereditarily normalized application $`(\mathrm{nf}(t_1\,u) : \mathrm{nf}(B[0 := u]))`$.

The function $\delta(n)$ sums the AST leaf counts of all subjects $t$ emitted at stage $n$ in the empty context, counting distinct derivations with multiplicity. Direct evaluation of the 1,472-bit worker matches the Python reference [coc_kernel.py](../../bb-x-2/diagonal-milestones/coc_kernel.py) on every tested stage:

| Stage $n$ | Emitted judgments | Subject leaf sum $\delta(n)$ | Closed β-normal form | Normal-form BLC bits |
|---:|---:|---:|---|---:|
| 0 | 0 | 0 | $C_0$ | 6 |
| 1 | 1 ($\star:\Box$) | 1 | $C_1$ | 11 |
| 2 | 4 ($\star:\Box$, $\Pi x{:}\star.\star:\Box$, $\Pi x{:}\star.x:\star$, $\lambda x{:}\star.x:\Pi x{:}\star.\star$) | 7 | $C_7$ | 41 |
| 3 | 31 | 97 | $C_{97}$ | 491 |

## Normal-form size

For any closed term $U$ whose open normal form on fresh distinct variables $f, x$ is $`U\,f\,x =_\beta f^N(x)`$ with $N \ge 2$, the closed β-normal form of $U$ is literally the Church numeral $`C_N = \lambda f.\lambda x.f^N(x)`$. By standardization, head reduction of closed $U$ must reach an abstraction because $`U\,f\,x`$ has a head normal form. After substituting $f$, head reduction must expose a second abstraction, since otherwise the head would be $f$ and applying it to $x$ would leave $x$ as the final direct operand of $f$, contradicting the single operand $f^{N-1}(x) \ne x$. Normalizing the body under fresh binders gives $`\lambda f.\lambda x.f^N(x)`$. In BLC, the two binders cost 4 bits, the terminal variable $x$ (`10`) costs 2 bits, and each of the $N$ applications of $f$ (`01 110`) costs 5 bits, giving exactly $5N + 6$ bits. [Source callback proof](../../bb-x-2/diagonal-milestones/OBSERVER.md#the-raw-coc-source-yields-the-required-open-normal-form)

## Why the normal forms exceed Loader's number and the larger diagonal

Write $T(0) = 1$ and $T(h+1) = 2^{T(h)}$. Loader's program `pure.c` maintains a global pairing accumulator $a$ via $p(u, v) = (2u+1)2^v$ and computes $x_1 = D(99, 0)$ followed by $`x_{i+1} = D(x_i, x_i)`$ for $i = 1, \ldots, 4$, where $D(n, a)$ is the accumulator after parsing $n$ from starting state $a$. The comparison $`D^5(99) = x_5 < \delta^{15}(2) < \delta^{16}(2)`$ combines three pieces proved in full in the linked documents.

1. **Tower lower bound on $\delta$.** The impredicative Church natural type $\mathrm{Nat} = \Pi X{:}\star.(X \to X) \to X \to X$ and the normal terms for `one`, `double`, `exp2`, and `tower` ($`h \mapsto T(h)`$) all type-check in strict CoC at constructor height at most 15. Replaying `double` $k$ times from `one` and applying `tower` yields the Church numeral $T(2^k)$ by stage $16 + k$, giving $`\delta(s) \ge T(2^{s-16})`$ for all $s \ge 16$. Since $\delta(2) = 7$ and $\delta(4) = 5{,}304$, monotonicity gives $`\delta^2(2) \ge 5{,}304`$ and $`\delta^3(2) \ge T(2^{5288})`$.
2. **First call $x_1 = D(99, 0)$.** Direct replay of Loader's bootstrap yields $C(99) = 30{,}418$ accumulator updates and maximum weighted syntax size $H(99) = 7$. The general pairing bound $`D(n, a) \le T(2 \cdot 3^n + 5H(n) + n + 16)`$ (for $0 \le a \le n$) gives $30{,}418 \le x_1 \le T(60{,}986) < \delta^3(2)$.
3. **Remaining four calls.** For every $n \ge 128$, translating Loader's derivations into strict CoC (encoding exceptional kind abstractions via virtual binders and bounding dynamically exposed product types via raw type synthesis and Beckmann's simply typed normalization bound) gives weighted syntax size $`H(n) \le 10(\delta^2(n) + 1)^2 < 2^{\delta^2(n) - 20}`$. Substituting into the pairing bound yields $D(n, a) < \delta^3(n)$ for all $0 \le a \le n$. Since $x_1 > 128$, composing four times gives $x_2 < \delta^6(2)$, $x_3 < \delta^9(2)$, $x_4 < \delta^{12}(2)$, and $`D^5(99) = x_5 < \delta^{15}(2) < \delta^{16}(2)`$.

For `coc-1542.blc`, put $X = 2\uparrow\uparrow\uparrow 5$. Because $a^a \ge 2^a$ for $a \ge 2$, the clock satisfies $`B = g^4(2) \ge T(T^3(2)+1) = 2^{T^4(2)} = 2^X`$. At every $m \ge 2$, strict CoC emits both $\star : \Box$ (1 leaf) and the $m$-leaf closed product $`A_m = \Pi x_1{:}\star.\cdots\Pi x_{m-1}{:}\star.\star : \Box`$, giving $\delta(m) \ge m + 1$. Thus $\delta^{B-2}(2) \ge B > X$, monotonicity yields $\delta^{B-1}(2) \ge \delta(X)$, and the final iteration gives $\delta^B(2) > \delta(X)$ as well as $\delta^B(2) > \delta^{16}(2)$. [Finite translation](../../bb-x-2/diagonal-milestones/loader-translation.md) · [Stateful accumulator bound](../../bb-x-2/diagonal-milestones/loader-accumulator.md) · [Clock and growth](../../bb-x-2/diagonal-milestones/CLOCK.md) · [Original Loader program](https://github.com/rcls/busy/blob/82d729e4f9d251ffd568d6db5c60a75d09f8c260/pure.c)

## Verification

Run the zero-dependency standalone checker directly in this directory with Python 3.10 or later:

```sh
python3 -IB check_lam.py
```

This script has no external imports and no sibling-directory dependencies. It parses [coc-1508.lam](coc-1508.lam), encodes it to standard BLC, asserts exact bit-for-bit equality and SHA-256 identity with [coc-1508.blc](coc-1508.blc), checks every component bit count in the table above, checks that [coc-1542.blc](coc-1542.blc) wraps the identical 1,472-bit worker in the $B = g^4(2)$ clock, verifies both outer iteration schedules by β-normalization with the worker held inert, and evaluates the worker on stages 0 through 3 to exact closed Church numerals `0, 1, 7, 97` (`6, 11, 41, 491` BLC bits).

To run both the standalone `.lam` checker and the cross-package consistency check against [diagonal-milestones/](../../bb-x-2/diagonal-milestones/) (`certificates.json` and `coc-source.json`), run:

```sh
sh verify.sh
```

To compile the named listing with John Tromp’s tool, run `blc blc coc-1508.lam`. With `blc` on your path, `BLC=blc sh verify.sh` also compares its output against all 1,508 archived bits. [Tested AIT revision](https://github.com/tromp/AIT/tree/c134cf1a737b4711ea515e2500d9bcac54ea5d3e)

© 2026 maxilism. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
