# Audit Walkthrough: Pure BLC `Con(CombNF)` (`1,113` Bits) and `Con(CombNF + AxCount)` (`1,175` Bits)

*maxilism · CC BY 4.0*

**Attribution:** Stratified combinatory logic ($`C_0`$ / `TRC`) is due to **M. R. Holmes** (1991). The 3-primitive 6-axiom universal theory `CombNF` and its 7-axiom `CombNF + AxCount` extension are due to **R. Gutin**. The consistency proofs `Con(Mac) => Con(NF)` and $`\mathrm{ZFC} \vdash \mathrm{Con}(\mathrm{NF} + \mathrm{AxCount})`$ are due to **M. R. Holmes and S. Wilshaw** (2024). BLC conventions follow **John Tromp**.

---

## Release Manifest

Each deliverable is a closed pure BLC term normalizing under pure $`\beta`$-reduction to $`I = \lambda z.\, z`$ **if and only if** its target theory proves $`\bot`$.

| Deliverable | Theory and Consistency Base | `.lam` Lines | `.textbook.lam` | Bits | Nodes | On-Disk SHA-256 (`.blc`) |
|---|---|---:|---:|---:|---:|---|
| `con-combnf-nf-v3.blc` | `CombNF` ($`\equiv_{\mathrm{con}}`$ `NF` $`\equiv_{\mathrm{con}}`$ `Mac` $`\equiv_{\mathrm{con}}`$ `TSTI` $`\equiv_{\mathrm{con}}`$ `CoC`) | 112 | 1,521b (383n) | **1,113** | 406 | `a992e289a36682d0dfe9a1033b49aef5ebd9bfa928a57aab4868f5f009d6baf2` |
| `con-combnf-axcount-v3.blc` | `CombNF + AxCount` ($`> \mathrm{Con}(\mathrm{Z})`$, consistent from `ZFC`) | 131 | 1,679b (403n) | **1,175** | 429 | `49e810f9745188e6c44c0d065e83465fa8ec7fc4c8461990e22687ef6cb410be` |

---

## Layer 1: Mathematical Specification (`.textbook.lam`)

### 1.1 Universal Combinatory Theories (`CombNF` and `CombNF + AxCount`)

Over signature $`\Sigma = \{q, A, B\}`$ (constant $`q = 0`$, binary application $`A(x,y) = xy`$, binary extensionality witness $`B(x,y) = H(x,y)`$), `CombNF` sets $`r := (qq)q`$, $`b := (q(qq))r`$ and asserts six quantifier-free universal axioms:
1. $`H(x, x)y = x`$
2. $`bxyz = (x H(z,z))(yz)`$
3. $`xy = y \implies (qx)y = b`$
4. $`xy \neq y \implies (qx)y = r`$
5. $`x H(x, y) = y H(x, y) \implies x = y`$
6. $`q(qq) \neq qq`$

`CombNF` is mutually interpretable with `FunctionNF` / `NFU + Inf` and equiconsistent with `NF`, `Mac`, `TSTI`, and strict `CoC`. Non-halting is unconditional under `Con(Mac)` via Holmes and Wilshaw (2024).

`CombNF + AxCount` redefines $`b := (rq)q`$, replaces Ax 3 with $`xy = y \implies (qx)y = qq`$ and Ax 6 with $`qq \neq q`$, and adds Ax 7: $`(r(rx))q = rx`$. Inside `CombNF`, $`b q y z = (q(Kz))(yz) = q y z`$, so Axiom 5 forces the algebraic identity $`b q = q`$. Along the sequence $`a_0 = rq`$, $`a_{n+1} = r a_n`$ (satisfying $`a_{n+1} q = a_n`$ and $`a_0 q = b`$), any finite cycle of any period $`k \ge 1`$ gives $`a_{2k} = a_0`$, forcing $`a_{2k-1} = b`$, $`a_{2k-2} = b q = q`$, $`b = r a_{2k-2} = r q = a_0`$, $`q = b q = a_0 q = b`$, and $`q q = b q = q`$, directly contradicting Ax 6' ($`q q \neq q`$). Thus $`\{a_n : n \in \omega\}`$ is an infinite strongly Cantorian set witnessed inside the model by the set-function $`r`$ itself (which realizes $`K`$ restricted to $`\{a_n\}`$), yielding Rosser's `AxCount` ($`> \mathrm{Con}(\mathrm{Z})`$) while remaining consistent from `ZFC`.

### 1.2 Layered Partial-Model Search (Why There Is No Finite-Model Trap)

Because every axiom is purely universal over finite $`\Sigma \ni q`$ with max term depth $`L`$, `con-combnf-*-v3.blc` searches at stage $`k = 0, 1, \dots`$ over finite total tables $`A, B : \{0, \dots, M(k) - 1\}^2 \to \{0, \dots, M(k) - 1\}`$ with $`q = 0`$, checking the axioms **only for variables $`x, y, z`$ in the $`k`$-step generated subset $`S_k`$** (not the full domain `dom`):
- **No finite-model trap:** Initial domain size is $`M(0) = \mathrm{two}\;\mathrm{two}\;\mathrm{two}\;\mathrm{two}\;\mathrm{two} = 2^{65536}`$ with $`M(k+1) = 2^{M(k)}`$. For `CombNF`, $`L = 6`$ and $`\lvert T_6(\Sigma) \rvert \le 5.7 \times 10^{25} \ll 2^{65536}`$. For `CombNF + AxCount`, $`b = (rq)q`$ has depth $`4`$, giving $`L = 7`$ (`A (A (A b x) y) z` at depth $`k + 7`$) and $`\lvert T_7(\Sigma) \rvert \le 6.5 \times 10^{51} \ll 2^{65536}`$, with $`2^M > M + 2M^2`$ preserving $`M(k) > \lvert T_{k+L} \rvert`$ for all $`k \ge 0`$. Any infinite model $`\mathcal{M} \models \Gamma`$ embeds its depth-$`(k+L)`$ Herbrand fragment into $`\{0, \dots, M(k)-1\}`$ with arbitrary padding outside $`U_{k+L-1}`$, yielding a $`k`$-valid table at every $`k \ge 0`$.
- **Completeness:** If a $`k`$-valid table exists for every $`k \ge 0`$, the induced partial congruences on $`T_{k+L}(\Sigma)`$ form a finitely branching infinite tree. Konig's Lemma yields a full Herbrand quotient model $`\mathcal{T}(\Sigma)/{\equiv} \models \Gamma`$. Thus the loop halts to $`I = \lambda z.\, z`$ iff $`\Gamma`$ is inconsistent.

---

## Layer 2: Compression and Machine-Checked Pure-$`\beta`$ Equivalence

Domain elements are Scott numerals (`0 = F`, `S n = \s.\z. s n`), and `pow_fn` directly enumerates functions $`f : \{0, \dots, M - 1\} \to X`$ via `m (\r.\c.\n. xs (\x. r (\f. c (\i. i f x)))) (\c. c F)`, so table lookup is bare lambda application `A x y` (eliminating ASTs, `get`, and lookup recursion). Pure-$`\beta`$ let-hoisting, argument permutation, and shared subterm factoring compress `.textbook.lam` from `1,521b` (`383n`) to `1,113b` (`406n`) for `CombNF` and from `1,679b` (`403n`) to `1,175b` (`429n`) for `CombNF + AxCount`. Open NbE with `[M = \x. x x, C2 = \f.\x. f (f x)]` opaque (`eta = False`) verifies exact pure-$`\beta`$ equivalence between `.textbook.lam` and `.blc`.

---

## Layer 3: Bit-for-Bit Encoding (`.lam` $`\to`$ `.blc`) and Primary Attack Surfaces

Both `.blc` files are closed, prefix-free, pure ASCII `{0,1}` with **zero trailing newline** (`wc -c` equals bit length, and on-disk `sha256sum` matches the manifest). Both `.lam` files are multi-line (`112` and `131` lines), strict single-binder syntax (`\a.\b.`), compiling bit-for-bit to `.blc` with zero hidden $`\beta`$-steps.

**One-command check (from the parent directory or this directory):**

```sh
ulimit -v 2097152 && python3 -IB ../verify_all.py
```

Or run an isolated core check on this directory using `../blc_tools.py`:

```sh
ulimit -v 2097152 && PYTHONPATH=.. python3 -B -c '
import hashlib, pathlib
from blc_tools import compile_pinned_ait, parse_bits, encode, check_beta_equiv_open
M = compile_pinned_ait(r"\x. x x")[0]
C2 = compile_pinned_ait(r"\f.\x. f (f x)")[0]
for v, b, h in [
    ("nf", 1113, "a992e289a36682d0dfe9a1033b49aef5ebd9bfa928a57aab4868f5f009d6baf2"),
    ("axcount", 1175, "49e810f9745188e6c44c0d065e83465fa8ec7fc4c8461990e22687ef6cb410be"),
]:
    raw = pathlib.Path(f"con-combnf-{v}-v3.blc").read_bytes()
    assert len(raw) == b and hashlib.sha256(raw).hexdigest() == h
    blc = parse_bits(raw.decode("ascii"))
    assert encode(blc) == raw.decode("ascii")
    _, lam_bits = compile_pinned_ait(pathlib.Path(f"con-combnf-{v}-v3.lam").read_text("ascii"))
    assert lam_bits == raw.decode("ascii")
    tb, _ = compile_pinned_ait(pathlib.Path(f"con-combnf-{v}-v3.textbook.lam").read_text("ascii"))
    assert check_beta_equiv_open(tb, blc, [M, C2])
print("ALL COMBNF CHECKS PASSED")
'
```

| Attack Surface | Failure Mode to Test | Exact Verification Criterion |
|---|---|---|
| Finite-model trap | Checking axioms on `dom` instead of $`S_k`$ (which would falsely halt since `NF` has no finite models) | Verify `allS` ranges strictly over `S = k step (\c. c F)`. Test `m = 2`: `k = 0` finds valid tables (`-> T`) on `CombNF` and advances to `k = 1`, where `0/256` tables pass (`-> I`), while `AxCount` halts to `I` at `k = 0`. |
| Term-depth overflow in `AxCount` | Depth $`k + 7`$ exceeding $`M(k)`$ | Confirm $`b = (rq)q`$ has depth $`4`$, $`\lvert T_7(\Sigma) \rvert \le 6.5 \times 10^{51} \ll 2^{65536} = M(0)`$, and $`2^M > M + 2M^2`$ for all $`k \ge 0`$. |
| Finite-cycle collapse in `AxCount` | Finite range of $`r`$ satisfying Ax 1 through 7 in `NF + ¬AxCount` | Verify `CombNF ⊢ b q = q`, ruling out every finite cycle of any period $`k \ge 1`$ on $`a_{n+1} = r a_n`$ via $`q q = b q = q`$ (contradicting Ax 6') and forcing an infinite strongly Cantorian set witnessed by $`r`$. |
| Out-of-bounds `pow_fn` indexing | Reading $`i \ge M(k)`$ | Verify every `A u v`, `B u v` outputs an element of `dom = [0, ..., M(k) - 1]`. |
