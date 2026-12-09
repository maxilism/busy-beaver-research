# Audit Walkthrough: Sub-1,200-Bit Strict Calculus of Constructions (`1,193` Bits)

*maxilism · CC BY 4.0*

**Attribution:** The self-bootstrapping `s (\a. a) s (\a. a)` driver ($`\delta_{\mathrm{nc5}}^{19}(1)`$) is due to **`samb3984`** (bbchallenge Discord). The Binary Lambda Calculus (BLC) wire format and pinned single-binder `Lambda.lhs` grammar follow John Tromp's `AIT` specification.

This document separates the release into three auditable layers: mathematical specification (`.textbook.lam`), pure-$`\beta`$ compression (`.textbook.lam` $`\leftrightarrow`$ `.blc`), and bit-for-bit encoding (`.lam` $`\to`$ `.blc`) with concrete adversarial checks.

---

## Release Manifest

| Deliverable | System | Driver / Role | Bits | Nodes | `.lam` Lines | `.textbook.lam` | On-Disk SHA-256 (`.blc`) |
|---|---|---|---:|---:|---:|---:|---|
| `coc-1193.blc` | Strict $`\lambda C`$ | `s (\a. a) s (\a. a)` | **1,193** | 443 | 93 | 1,213b (428n) | `55e1741ea89e19501d3197c4704bfaa2a9863a6b8aeac13629f61335e70943c2` |
| `coc-worker-1171.blc` | Strict $`\lambda C`$ | Standalone closed worker | **1,171** | 432 | 90 | 1,191b (417n) | `0f7010a606d81a8855b8c63f7911c779935376719b3ab58aa5374c0309e0ccc4` |
| `coc-s1s1s1-1203.blc` | Strict $`\lambda C`$ | `s (\a. a) s (\a. a) s (\a. a)` | **1,203** | 448 | 93 | 1,223b (433n) | `62f0df3e6156923c9e48bfb7e0e126182e51b1971a70ad1ec6627be6a1528d47` |
| `coc-lcp-1187.blc` | Automath $`\lambda C^+`$ | `s (\a. a) s (\a. a)` | **1,187** | 439 | 85 | 1,208b (424n) | `ad3aee9794e77c358e81f7bf6ddc24b6b8d35a8bcf8fe5932eabbccfd0ba5044` |
| `coc-lcp-worker-1165.blc` | Automath $`\lambda C^+`$ | Standalone closed worker | **1,165** | 428 | 82 | 1,186b (413n) | `27e492eb04c96380f2d3aa73317c13eddafed606fc44ae5495df71db8cd34ff0` |

---

## Layer 1: Mathematical Specification (`.textbook.lam`)

### 1.1 Five-Shape `{Nil, Cons}` AST (`nc5`) and Hereditary Substitution

Let $`\mathsf{N} := \lambda a.\,\lambda b.\, a`$ (`Nil`), $`\mathsf{C}\, x\, y := \lambda n.\,\lambda c.\, c\, x\, y`$ (`Cons`), $`\mathsf{S}\, x := \mathsf{C}\, \mathsf{N}\, x`$, $`\mathsf{V}\, k := \mathsf{S}\,(\mathsf{S}\, k)`$, and $`\mathsf{vs}\, j := \mathsf{S}\,(\mathsf{V}\, j)`$. Normal de Bruijn terms are encoded over $`\{\mathsf{N}, \mathsf{C}\}`$ with five pairwise disjoint shapes:

| CoC Term | `nc5` Encoding | Disjoint `(root, x, y)` Signature |
|---|---|---|
| $`\square`$ (`Box`) | $`\mathsf{N}`$ | `Nil` |
| $`\star`$ (`Star`) | $`\mathsf{S}\, \mathsf{N} = \mathsf{C}\, \mathsf{N}\, \mathsf{N}`$ | `Cons Nil Nil` |
| $`\mathsf{Var}\, k`$ | $`\mathsf{V}\, (\mathsf{S}^k \mathsf{N}) = \mathsf{C}\, \mathsf{N}\, (\mathsf{C}\, \mathsf{N}\, (\mathsf{S}^k \mathsf{N}))`$ | `Cons Nil (Cons Nil k)` |
| $`\mathsf{Bind}\, a\, b`$ ($`\lambda x{:}a.\, b`$ or $`\Pi x{:}a.\, b`$) | $`\mathsf{C}\, (\mathsf{C}\, a\, b)\, \mathsf{N}`$ | `Cons (Cons a b) Nil` |
| $`\mathsf{App}\, a\, b`$ | $`\mathsf{C}\, a\, b`$ | `Cons a b` with $`a \neq \mathsf{N},\, b \neq \mathsf{N}`$ |

Disjointness holds at every stage $`d \ge 0`$. Because $`\square`$ has no type in $`\lambda C`$ or $`\lambda C^+`$, neither operand of `App` and no binder domain can ever equal $`\mathsf{N}`$. Although raw untyped binder erasure collides (for example, $`\lambda X{:}\star.\, X`$ and $`\Pi X{:}\star.\, X`$ both erase to $`\mathsf{Bind}\, \star\, (\mathsf{Var}\, 0)`$), `derive` only compares types in the Type Case or terms at a common normal type (Same-Type Case). Because no $`\lambda`$ is sorted in $`\{\star, \square\}`$ and no $`\Pi`$ has a $`\Pi`$-type (Church-Rosser), structural induction along neutral spines guarantees typed-matcher injectivity: `eq A Tu` succeeds if and only if $`A = T_u`$ with identical $`\lambda`$ and $`\Pi`$ tags.

Hereditary substitution `h env t` traverses `t` in normal form and delegates application reduction to the shared helper `appFn h rb ra`:
- If `ra = Bind A b` (`ry = Nil`, `rx = Cons A b`), `appFn` reduces to `h (\n. n rb (\v. V)) b` $`= b[0 := \mathrm{rb}]`$.
- If `ra` is neutral (`Var k` or `App _ _`, so `ry = Cons _ _`), `appFn` constructs `Cons ra rb` $`= \mathsf{App}\, \mathrm{ra}\, \mathrm{rb}`$.

Because `t1`, `T1`, and `u` are already in $`\beta`$-normal form at every derivation stage, `on` reuses `appFn h u` directly on `t1` and `T1` without re-traversing `t1` or `u`.

### 1.2 PTS Typing Rules: Strict $`\lambda C`$ (`1,193b`) vs Automath $`\lambda C^+`$ (`1,187b`)

Each stage shifts by one relative to the empty-base reference kernel: `r0 = \a. a` with `base0 = \c. c (S N) N` emits the single sort axiom $`\star : \square`$ at worker input $`D = 0`$ (reference stage 1). At each inference step, given $`\Gamma \vdash t_1 : T_1`$:
1. **Context Extension (`do_ext`, triggered when $`T_1 \in \{\star, \square\}`$):** Shift $`\Gamma`$ and $`t_1`$ via `sh = h vs`, extend to $`\Gamma' = (\mathsf{Var}\, 0 : \mathrm{sh}\, t_1) :: \mathrm{sh}(\Gamma)`$, and for each derived $`\Gamma' \vdash t_2 : T_2`$ define `pi = c (P1 t2) T2` (product $`\Pi t_1.\, t_2 : T_2`$) and `lm = c (P1 t2) (P1 T2)` (abstraction $`\lambda t_1.\, t_2 : \Pi t_1.\, T_2`$).
   - **Strict $`\lambda C`$ (`coc-1193.blc`, `coc-worker-1171.blc`, `coc-s1s1s1-1203.blc`):**
     - $`T_2 = \square`$: emit `pi` only ($`\Pi t_1.\, t_2 : \square`$). Strictly forbids $`\lambda t_1.\, t_2 : \Pi t_1.\, \square`$.
     - $`T_2 = \star`$: emit both `pi` and `lm` ($`\Pi t_1.\, t_2 : \star`$ and $`\lambda t_1.\, t_2 : \Pi t_1.\, \star`$).
     - Otherwise ($`T_2`$ is `Var`, `Bind`, or `App`): emit `lm` only ($`\lambda t_1.\, t_2 : \Pi t_1.\, T_2`$). By Barendregt's Type Correctness Lemma for $`\lambda C`$, $`T_2 \neq \square`$ is well-sorted, so $`\Pi t_1.\, T_2`$ is valid.
   - **Automath $`\lambda C^+`$ (`coc-lcp-1187.blc`, `coc-lcp-worker-1165.blc`):**
     - $`T_2 = \square`$ emits **both** `pi` and `lm` ($`\lambda t_1.\, t_2 : \Pi t_1.\, \square`$, a kind-level macro). Because `do_ext` still restricts context extensions to $`T_1 \in \{\star, \square\}`$, no context variable can hold a superkind $`\Pi \vec{x}.\, \square`$, so every superkinded application reduces immediately to strict $`\lambda C`$, preserving strong normalization.
2. **Application Elimination (`on`, triggered when $`T_1 = \mathsf{Bind}\, A\, B`$):** For every $`\Gamma \vdash u : T_u`$, test `eq A Tu`. On a match, emit `appFn h u t1 : appFn h u T1`.

Exact judgment counts and `nc5` leaf sums verified 1-for-1 against an independent Barendregt PTS typechecker:

| Worker Input $`n`$ (Ref Stage $`n+1`$) | Strict $`\lambda C`$ Judgments | $`\delta_{\mathrm{nc5}}(n)`$ | $`\lambda C^+`$ Judgments | $`\delta_{\lambda C^+}(n)`$ |
|---|---:|---:|---:|---:|
| $`n = 0`$ (Ref 1) | 1 | 2 | 1 | 2 |
| $`n = 1`$ (Ref 2) | 4 | 19 | 5 | 24 |
| $`n = 2`$ (Ref 3) | 31 | 303 | 43 | 407 |
| $`n = 3`$ (Ref 4) | 960 | 17,545 | 1,633 | 27,934 |

### 1.3 Dominance Proof: $`\delta_{\mathrm{nc5}}^{19}(1) > D_{\mathrm{Loader}}^5(99)`$

Let $`s`$ denote `coc-worker-1171`. Because the identity combinator $`I := \lambda a.\, a`$ satisfies $`I\, \mathrm{step} \to_\beta \mathrm{step} \leftarrow_\beta C_1\, \mathrm{step}`$, and the outer accumulator `sum` returns a Church-list fold $`\lambda w.\, f^{\delta_{\mathrm{nc5}}(1)}\, w`$, pure $`\beta`$-reduction yields the canonical Church numeral:

```math
s\, (\lambda a.\, a) \;\to_\beta^*\; C_{\delta_{\mathrm{nc5}}(1)} \;=\; C_{19}.
```

Applying the `samb3984` driver therefore computes, under standard BLC **normal-order** (leftmost-outermost) pure $`\beta`$-reduction with zero $`\eta`$-steps:

```math
(\lambda s.\, s\, I\, s\, I)\, w \;\to_\beta^*\; C_{19}\, w\, I \;\to_\beta^*\; w^{19}(I) \;=\; w^{18}(C_{19}) \;\to_\beta^*\; C_{\delta_{\mathrm{nc5}}^{19}(1)} \;=\; C_{\delta_{\mathrm{nc5}}^{18}(19)}.
```

*(Reduction strategy note: termination holds under standard BLC normal-order reduction, which always reaches the unique $`\beta`$-normal form when one exists. Because the untyped BLC binaries use unguarded self-application fixed points `h0 h0`, `eq0 eq0`, and `sum0 sum0`, they diverge under strict call-by-value evaluation, separate from strong normalization of the object calculus $`\lambda C`$.)*

Since every stage contains $`\star : \square`$ with $`\mathrm{leaves}_{\mathrm{nc5}}(\star) = 2 > 1 = \mathrm{ast\_leaves}(\star)`$ and $`\mathrm{leaves}_{\mathrm{nc5}}(t) \ge \mathrm{ast\_leaves}(t)`$ on all terms, the one-stage shift gives $`\delta_{\mathrm{nc5}}(n) > \delta(n+1) > \delta(n)`$ for all $`n \ge 0`$. Monotonicity and $`\delta_{\mathrm{nc5}}(1) = 19 > 2`$ yield (with the final link $`\delta^{15}(2) > D_{\mathrm{Loader}}^5(99)`$ imported from the prior `coc` baseline):

```math
\delta_{\mathrm{nc5}}^{19}(1) \;=\; \delta_{\mathrm{nc5}}^{18}(19) \;>\; \delta_{\mathrm{nc5}}^{18}(2) \;>\; \delta_{\mathrm{nc5}}^{16}(2) \;>\; \delta^{15}(2) \;>\; D_{\mathrm{Loader}}^5(99).
```

The companion `coc-s1s1s1-1203.blc` adds one more `s (\a. a)` (`+10` bits) to compute $`C_{\delta_{\mathrm{nc5}}^{\delta_{\mathrm{nc5}}^{19}(1)}(1)}`$. For `coc-lcp-1187.blc`, $`w_{\lambda C^+}(I) = C_{24}`$, yielding $`C_{\delta_{\lambda C^+}^{24}(1)} = C_{\delta_{\lambda C^+}^{23}(24)}`$.

---

## Layer 2: Compression and Machine-Checked Pure-$`\beta`$ Equivalence

Starting from the prior `1,213`-bit strict $`\lambda C`$ release (`coc-1213.blc`, built from the `1,181`-bit worker plus a `+32`-bit net `two`-shared `16`-iteration wrapper), the exact `-20`-bit reduction to `1,193` bits decomposes into three isolated changes:

| Change | Scope | Bit Delta | Exact Mechanism |
|---|---|---:|---|
| `samb3984` driver `(\s. s (\a. a) s (\a. a))` | Outer driver | **-10b** net | `22`-bit driver replaces the `+32`-bit `two`-shared `16`-iteration wrapper (`V = two S` reverts to `\k. S (S k)` inside the `1,181`-bit worker $`\to`$ `1,203b`). |
| Shared `appFn` helper | Strict $`\lambda C`$ and $`\lambda C^+`$ | **-5b** | Replaces `hv = h V` and `h V (Cons x u)` in `on` with direct `appFn h u t1` and `appFn h u T1` shared with `app_br` inside `h`. |
| Continuation-style `T2` dispatch (`new_k`) | Strict $`\lambda C`$ only | **-5b** | Hoists `\lm.` inside `T2` branches as `\k.`, reducing de Bruijn variable depths on `lm` from `2..4` to `0` (`\k. k`). |
| **Total (`1,213b` $`\to`$ `1,193b`)** | **Strict $`\lambda C`$** | **-20b** | Worker: `1,181b` $`\to`$ `1,171b`. Closed term: `1,213b` $`\to`$ `1,193b`. |

In `.lam` / `.blc`, three pure-$`\beta`$ structural transformations are applied over `.textbook.lam` (`1,213b` $`\to`$ `1,193b` on `coc-1193`, `-20b`):
1. **Shared subterm hoisting:** `v0 = V (\a.\b. a)` is bound once and shared between `hLift` and `doExt`.
2. **Self-application fixed points:** Standard `Y = \f. (\x. x x) (\x. f (x x))` is unfolded locally into unguarded self-application pairs `h0 h0`, `eq0 eq0`, and `sum0 sum0`, avoiding an outer `Y` binder (terminating under standard BLC normal-order reduction, and diverging under strict call-by-value).
3. **Argument reordering and let-hoisting:** `appFn` and `vs` are passed as parameters around `h` and the stage step to shorten de Bruijn indices.

**Machine-checked pure-$`\beta`$ verification (`eta = False`):** Treating `M = \x. x x` as an opaque constant atom (preventing divergent self-application unfolding while contracting all non-`M` redexes under normal-order NbE), `.textbook.lam` and `.blc` normalize to syntactically identical open normal forms for all five deliverables. Additionally, pure-$`\beta`$ equivalence holds for `coc-1193.blc` $`\equiv_\beta`$ `(\s. s (\a. a) s (\a. a)) <coc-worker-1171.blc>`, `coc-s1s1s1-1203.blc` $`\equiv_\beta`$ `(\s. s (\a. a) s (\a. a) s (\a. a)) <coc-worker-1171.blc>`, and `coc-lcp-1187.blc` $`\equiv_\beta`$ `(\s. s (\a. a) s (\a. a)) <coc-lcp-worker-1165.blc>`.

---

## Layer 3: Bit-for-Bit Encoding (`.lam` $`\to`$ `.blc`) and Independent Audit Checklist

### 3.1 Encoding Invariants

- Every `.blc` file consists purely of ASCII `0` and `1` with **zero trailing newline** (`wc -c` equals the exact bit length, and raw on-disk `sha256sum` equals the stripped bitstring SHA-256).
- Every `.blc` bitstring is a valid, prefix-free, closed Tromp BLC term (`00` abstraction, `01` application, $`1^{k+1}0`$ de Bruijn index $`k`$).
- Every `.lam` file is multi-line (`82` to `93` lines), pure 7-bit ASCII, uses strict single-binder syntax (`\a.\b.`, no grouped `\a b.`), and compiles directly to `.blc` with **zero hidden $`\beta`$-steps**.

### 3.2 One-Command Audit Instructions

Run the package verifier from the parent milestone directory (`coc-1193-zfc-1385-2340-milestones/`, Python 3.10+, standard library only):

```sh
ulimit -v 2097152 && python3 -IB ../verify_all.py
```

Or run an isolated check on this directory using `../blc_tools.py`:

```sh
ulimit -v 2097152 && PYTHONPATH=.. python3 -B -c '
import hashlib, pathlib
from blc_tools import compile_pinned_ait, parse_bits, normal, app, church, decode_church, check_beta_equiv_open
M = compile_pinned_ait(r"\x. x x")[0]
I = compile_pinned_ait(r"\a. a")[0]
for s, b, h in [
    ("coc-1193", 1193, "55e1741ea89e19501d3197c4704bfaa2a9863a6b8aeac13629f61335e70943c2"),
    ("coc-worker-1171", 1171, "0f7010a606d81a8855b8c63f7911c779935376719b3ab58aa5374c0309e0ccc4"),
    ("coc-s1s1s1-1203", 1203, "62f0df3e6156923c9e48bfb7e0e126182e51b1971a70ad1ec6627be6a1528d47"),
    ("coc-lcp-1187", 1187, "ad3aee9794e77c358e81f7bf6ddc24b6b8d35a8bcf8fe5932eabbccfd0ba5044"),
    ("coc-lcp-worker-1165", 1165, "27e492eb04c96380f2d3aa73317c13eddafed606fc44ae5495df71db8cd34ff0"),
]:
    raw = pathlib.Path(f"{s}.blc").read_bytes()
    assert len(raw) == b and hashlib.sha256(raw).hexdigest() == h
    blc = parse_bits(raw.decode("ascii"))
    _, lam_bits = compile_pinned_ait(pathlib.Path(f"{s}.lam").read_text("ascii"))
    assert lam_bits == raw.decode("ascii")
    tb, _ = compile_pinned_ait(pathlib.Path(f"{s}.textbook.lam").read_text("ascii"))
    assert check_beta_equiv_open(tb, blc, [M])
w = parse_bits(pathlib.Path("coc-worker-1171.blc").read_text("ascii"))
assert [decode_church(normal(app(w, church(k)))) for k in range(3)] == [2, 19, 303]
assert decode_church(normal(app(w, I))) == 19
wl = parse_bits(pathlib.Path("coc-lcp-worker-1165.blc").read_text("ascii"))
assert [decode_church(normal(app(wl, church(k)))) for k in range(3)] == [2, 24, 407]
assert decode_church(normal(app(wl, I))) == 24
print("ALL COC CHECKS PASSED")
'
```

### 3.3 Primary Attack Surfaces for Independent Auditors

| Attack Surface | Concrete Failure Mode to Test | Exact Verification Criterion |
|---|---|---|
| `new_k` `T2` dispatch in strict $`\lambda C`$ | Emitting `Lam t1 t2 : Pi t1 Box` ($`\lambda C^+`$ bleed) or `Type : Type` when $`T_2 = \square`$ (`Nil`) or $`T_2 = \star`$ (`Cons Nil Nil`) | Reduce `new_k` symbolically on all five `nc5` shapes. Confirm $`T_2 = \square \mapsto \mathrm{pi}`$ only, $`T_2 = \star \mapsto \mathrm{pi} \circ \mathrm{lm}`$, and `Var`/`Bind`/`App` $`\mapsto \mathrm{lm}`$ only. |
| `appFn` substitution and normal-form preservation | Variable capture under binders, unreduced $`\beta`$-redexes, or dead-`Nil` crash when `ra` is `Box`/`Star` | Confirm `appFn` is called only on well-typed `ra` of $`\Pi`$-type or `T1 = Bind A B`. Verify `hLift` shifts `rb` under inner binders and `nc5` matches independent Barendregt PTS `1, 4, 31, 960` (`960/960` at stage 4). |
| `Bind` ($`\lambda = \Pi`$) collision in `eq A Tu` | Raw erasure collision ($`\lambda X{:}\star.\, X`$ vs $`\Pi X{:}\star.\, X`$ at stage 2) causing a false type match or false $`\beta`$-reduction | Verify `do_ext` only treats `T1` in the Type Case and `on` only matches `A` (domain of $`\Pi`$) against `Tu`. Check direct BLC extraction for stages `0..2` (`1, 4, 31` judgments, zero spurious matches). |
| `s (\a. a) s (\a. a)` driver semantics | Non-canonical output NF, off-by-one iteration count, or accidental reliance on $`\eta`$-equivalence for `I` vs $`C_1`$ | Evaluate raw `coc-worker-1171.blc` on `I = \a. a`. Verify exact canonical Church NF $`C_{19}`$ (bit length $`5 \cdot 19 + 6 = 101`$), giving $`19`$ iterations $`\ge 15`$ stages over $`D_{\mathrm{Loader}}^5(99)`$. |
| Pure-$`\beta`$ equivalence and self-application fixed points | Divergent or non-equivalent unfolding between `Y` in `.textbook.lam` and `h0 h0`/`eq0 eq0`/`sum0 sum0` in `.blc` | Run clean-room NbE with `M = \x. x x` opaque (`eta = False`) on `.textbook.lam` vs `.blc`. Verify exact syntactic identity of open normal forms. |
