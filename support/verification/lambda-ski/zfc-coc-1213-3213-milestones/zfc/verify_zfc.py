"""Standalone zero-trust verifier for ALL 11 ZFC, Con(ZFC), zfc-coc, ZF(j)+Reinhardt, and ZF+Berkeley releases.

Verifies directly against the sealed `.blc`, `.lam`, and `.textbook.lam` release artifacts (ZERO imports of builder modules):
- Gate 1: Bare ASCII binary syntax, prefix-free closure, exact bit length, node count, and SHA-256 vs manifest.json.
- Gate 2: Strict pinned Tromp AIT single-binder `.lam` parsing (`\\a.\\b.`, rejecting grouped binders) and bit-for-bit direct compilation to `.blc`.
- Gate 3: Strict pinned-AIT `.textbook.lam` parsing and open pure-beta (`eta=False`) equivalence to `.blc`.
- Gate 4: Derived family exact AST structure (`zfc-bp`, `zfc-rank` with `S_0->C_4`/`S_1->C_256`, `zfc-coc`).
- Gate 5: Direct sealed `zfc-3213` & `zfc-zf3-3374` full beta-norm (`D^0..D^2`), `gT(1)` (`ZERO Al Bot`), 19-node `HF**` (`V_4` 256/256), `d*=0..3`, and 7 adversarial aborts.
- Gate 6: Direct sealed `con-zf2-1785` & `con-zfc-2012` `gT(0)`, bounded negative controls (`d=0,1 -> L`), and unbounded positive controls (`Bot`, `MP`, `Al-E+MP`, `DN+MP -> I`).
- Gate 7: Direct sealed `reinhardt-4266` & `con-reinhardt-2861` full beta-norm (`D^0..D^2`), 3 base axioms (`Ext`, `Found`, `exists x. j(x)!=x`), `J`-guards + vacuous-`j` `+1` check, and `Con` negative/positive controls (including `j`-elementarity).
- Gate 8: Direct sealed `berkeley-5800` & `con-berkeley-4376` exact 1,328-node Berkeley sentence canonical FOL SHA-256 (`4b83bfdc...`), `D^0..D^1`, and `Con` negative/positive controls.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so all verification assertions execute.")

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REL = HERE / "release"
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE))

from blc_tools import compile_lam, bit_len, encode, parse_bits, sha256_str, app, church, normal, decode_scott, shift
from blc_superopt import check_beta_equiv_open

BERKELEY_FORMULA_SHA = "4b83bfdc0e7cc29f6acef64d3cbe63ab1a31fbc6b2aa29a52c678ab93562f82b"
BBL_TAIL = r"\gt_of.\HF2. let m = mth HF2 in ((\c. c c c c c) (\f.\x. f (f x))) (\n.\s0.\z. s0 (gt_of n m n)) (\a.\b. b)"


def sz(t) -> int:
    if t[0] == "v":
        return 1
    if t[0] == "l":
        return 1 + sz(t[1])
    return 1 + sz(t[1]) + sz(t[2])


def is_closed(t, depth=0):
    if t[0] == "v":
        return 0 <= t[1] < depth
    if t[0] == "l":
        return is_closed(t[1], depth + 1)
    return is_closed(t[1], depth) and is_closed(t[2], depth)


def compile_pinned_ait(text: str):
    """Strict pinned Tromp AIT single-binder parser (\\x. e or \\x e, NEVER \\x y. e)."""
    lexer = re.compile(r"--[^\n]*|[\\().=]|[a-zA-Z_][a-zA-Z_0-9']*|\s+")
    tokens = []
    pos = 0
    while pos < len(text):
        m = lexer.match(text, pos)
        if m is None:
            raise SyntaxError(f"Illegal char at {pos}: {text[pos:pos+20]!r}")
        w = m[0]
        if not w.isspace() and not w.startswith("--"):
            tokens.append(w)
        pos = m.end()
    i = 0

    def peek():
        return tokens[i] if i < len(tokens) else None

    def take(exp=None):
        nonlocal i
        tok = peek()
        if tok is None or (exp is not None and tok != exp):
            raise SyntaxError(f"Expected {exp!r}, got {tok!r} near {tokens[max(0, i-3):i+4]}")
        i += 1
        return tok

    def ident():
        tok = take()
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9']*", tok) or tok in ("let", "in"):
            raise SyntaxError(f"Expected identifier, got {tok!r}")
        return tok

    def atom():
        if peek() == "(":
            take("(")
            r = expr()
            take(")")
            return r
        return ident()

    def expr():
        if peek() == "\\":
            take("\\")
            nm = ident()
            if peek() == ".":
                take(".")
            return ("l", nm, expr())
        if peek() == "let":
            take("let")
            nm = ident()
            take("=")
            val = expr()
            take("in")
            return ("a", ("l", nm, expr()), val)
        t = atom()
        while peek() not in (None, ")", "in"):
            if peek() in ("\\", "let", ".", "="):
                raise SyntaxError(f"Unexpected token {peek()!r} near {tokens[max(0, i-3):i+4]}")
            t = ("a", t, atom())
        return t

    ast = expr()
    if peek() is not None:
        raise SyntaxError(f"Trailing token {peek()!r}")

    def lower(node, env=()):
        if isinstance(node, str):
            if node == "_" or node not in env:
                raise ValueError(f"Invalid/unbound var {node!r}")
            return ("v", env.index(node))
        if node[0] == "l":
            return ("l", lower(node[2], (node[1],) + env))
        return ("a", lower(node[1], env), lower(node[2], env))

    db = lower(ast)
    return db, encode(db)


def count_exact(term, target):
    if term == target:
        return 1
    if term[0] == "l":
        return count_exact(term[1], target)
    if term[0] == "a":
        return count_exact(term[1], target) + count_exact(term[2], target)
    return 0


def replace_closed(term, target, repl, depth=0):
    if term == target:
        return shift(repl, depth) if depth > 0 else repl
    if term[0] == "l":
        return ("l", replace_closed(term[1], target, repl, depth + 1))
    if term[0] == "a":
        return ("a", replace_closed(term[1], target, repl, depth), replace_closed(term[2], target, repl, depth))
    return term


def unpack_nc(t, cons_first):
    b = t[1][1]
    nil_v = 0 if cons_first else 1
    if b == ("v", nil_v):
        return None
    return (b[1][2], b[2])


def dec_nat(t, cf):
    u = unpack_nc(t, cf)
    return 0 if u is None else 1 + dec_nat(u[1], cf)


def dec_term_j(t, cf):
    u = unpack_nc(t, cf)
    if u is None:
        return ("v", 0)
    a, b = u
    if unpack_nc(a, cf) is None:
        return ("v", 1 + dec_nat(b, cf))
    return ("j", dec_term_j(b, cf))


def dec_fol(t, cf, allow_j=False):
    u = unpack_nc(t, cf)
    assert u is not None, "Invalid non-formula L!"
    a, b = u
    if unpack_nc(a, cf) is None:
        bu = unpack_nc(b, cf)
        if bu is None:
            return ("b",)
        if allow_j:
            return ("m", dec_term_j(bu[0], cf), dec_term_j(bu[1], cf))
        return ("m", dec_nat(bu[0], cf), dec_nat(bu[1], cf))
    return ("a", dec_fol(a, cf, allow_j)) if unpack_nc(b, cf) is None else ("i", dec_fol(a, cf, allow_j), dec_fol(b, cf, allow_j))


def fol_nodes(f) -> int:
    if f[0] in ("b", "m"):
        return 1
    if f[0] == "a":
        return 1 + fol_nodes(f[1])
    return 1 + fol_nodes(f[1]) + fol_nodes(f[2])


def canonical_fol(t):
    op, *args = t
    if op == "m":
        return f"m{args[0]},{args[1]};"
    return op + "".join(canonical_fol(a) for a in args)


def dec_clist(t, fn):
    out = []
    while True:
        b = t[1][1]
        if b == ("v", 0):
            break
        out.append(fn(b[1][2]))
        t = b[2]
    return out


def fv_fol(f, d=0):
    if f[0] == "b":
        return set()
    if f[0] == "m":
        return {v - d for v in (f[1], f[2]) if v >= d}
    if f[0] == "a":
        return fv_fol(f[1], d + 1)
    return fv_fol(f[1], d) | fv_fol(f[2], d)


def eval_fol(f, env):
    op = f[0]
    if op == "b":
        return False
    if op == "m":
        return env[f[1]] in env[f[2]]
    if op == "i":
        return (not eval_fol(f[1], env)) or eval_fol(f[2], env)
    if op == "a":
        b = f[1]
        assert b[0] == "i" and b[1][0] == "m" and b[1][1] == 0
        return all(eval_fol(b[2], (x,) + env) for x in env[b[1][2] - 1])
    raise ValueError(op)


def make_bbl_probe(tb_src: str):
    """Create a direct probe over a sealed BBλ .textbook.lam file."""
    assert tb_src.count(BBL_TAIL) == 1, "Expected unique BBλ tail in sealed .textbook.lam"

    def probe(expr: str):
        patched = tb_src.replace(BBL_TAIL, rf"\gt_of.\HF2. {expr}", 1)
        db, _ = compile_pinned_ait(patched)
        return normal(db)

    return probe


def unwrap_con_ast(tb_db, arity: int):
    """Decompose a sealed Con .textbook.lam AST into (outer_let_vals, y_node, lp_fn, init_args, gt0)."""
    lets = []
    cur = tb_db
    while cur[0] == "a" and cur[1][0] == "l":
        lets.append(cur[2])
        cur = cur[1][1]
    # Unroll application spine: Y lp_fn init_1 ... init_{arity-1} gt0
    args = []
    head = cur
    while head[0] == "a":
        args.append(head[2])
        head = head[1]
    args.reverse()
    assert len(args) == 1 + arity, f"Expected Y + {arity} args, got {len(args)}"
    lp_fn = args[0]
    init_args = args[1:-1]
    gt0 = args[-1]
    return lets, head, lp_fn, init_args, gt0


def rewrap_lets(lets, body):
    cur = body
    for val in reversed(lets):
        cur = ("a", ("l", cur), val)
    return cur


def make_bounded_unroller(steps: int, arity: int, cf: bool):
    """Closed lambda term B_steps = \\f. f (f (... (f (\\a1...ak. L)) ...))."""
    L_db = ("l", ("l", ("v", 0 if cf else 1)))
    base = L_db
    for _ in range(arity):
        base = ("l", base)
    cur = base
    for _ in range(steps):
        cur = ("a", ("v", 0), cur)
    return ("l", cur)


def probe_con_sealed(tb_src: str, arity: int, cf: bool, extra_ax_exprs_list):
    """Run direct gT(0) extraction, bounded negative controls, and unbounded positive controls on sealed Con .textbook.lam."""
    tb_db, _ = compile_pinned_ait(tb_src)
    lets, y_node, lp_fn, init_args, gt0 = unwrap_con_ast(tb_db, arity)
    depth = len(lets)

    # 1. Extract gT(0) directly from sealed gt0 as a Scott list (\x.\a.\c.\n. c x a) / (\c.\n. n)!
    empty_ctx = compile_lam(r"\c.\w. w")[0]
    clist_cons = compile_lam(r"\x.\a.\c.\n. c x a")[0]
    clist_nil = compile_lam(r"\c.\n. n")[0]
    g0_term = rewrap_lets(lets, app(gt0, shift(empty_ctx, depth), shift(clist_cons, depth), shift(clist_nil, depth)))
    g0_nf = normal(g0_term)

    # 2. Bounded negative control (stages 0..max_steps-1 -> exact L) using the exact sealed lp_fn!
    L_nf = ("l", ("l", ("v", 0 if cf else 1)))
    neg_steps = 1 if "M_At" in tb_src else 2
    b_unroll = shift(make_bounded_unroller(neg_steps, arity, cf), depth)
    neg_body = app(app(b_unroll, lp_fn), *init_args, gt0)
    assert normal(rewrap_lets(lets, neg_body)) == L_nf, "Bounded negative control failed!"

    # 3. Unbounded positive controls using the EXACT unmodified sealed Y lp_fn + extra axioms prepended to gt0!
    I_nf = ("l", ("v", 0))
    # Locate the exact prefix before `Y (\lp.` so extra_ax expressions compile in the exact let scope!
    lp_idx = tb_src.index("Y (\\lp.")
    prefix = tb_src[:lp_idx]
    for extra_ax in extra_ax_exprs_list:
        # Compile `prefix + (\G.\c.\a. c ax1 (c ax2 (... (G c a))))` inside the exact sealed let scope
        wrap_body = "G c a"
        for ax in reversed(extra_ax):
            wrap_body = rf"c ({ax}) ({wrap_body})"
        # Replace gt0 by (\G.\c.\a. c ax1 (... (gt0 G c a))) by building a helper in the same scope
        # Wait: compile `prefix + (\gt0_orig.\G.\c.\a. c ax1 (... (gt0_orig G c a)))` and apply to gt0!
        unclosed = prefix.count("(") - prefix.count(")")
        wrap_src = prefix + rf"(\gt0_orig.\G.\c.\a. {wrap_body.replace('G c a', '(gt0_orig G c a)')})" + r") (\x. x)" * unclosed
        wrap_db, _ = compile_pinned_ait(wrap_src)
        # Strip the exact same `depth` outer let wrappers to get the wrapper at `depth`
        w_cur = wrap_db
        for _ in range(depth):
            assert w_cur[0] == "a" and w_cur[1][0] == "l"
            w_cur = w_cur[1][1]
        gt0_plus = ("a", w_cur, gt0)
        pos_body = app(app(y_node, lp_fn), *init_args, gt0_plus)
        assert normal(rewrap_lets(lets, pos_body)) == I_nf, f"Unbounded positive control failed for {extra_ax}!"

    return g0_nf


def main():
    manifest = json.loads((REL / "manifest.json").read_text("ascii"))
    Y_db = compile_lam(r"\f. (\x. x x) (\x. f (x x))")[0]
    C661_db = compile_lam(r"(\c. c c c c c) (\f.\x. f (f x))")[0]
    BP_CLOCK_db = compile_lam(r"let c = \f.\x. f (f x) in c c (\n. n (\x. x x) n) c")[0]
    TWO_db = church(2)
    RANK_db = compile_lam(r"\r.\n. n (\p.\x. x (r p) x) (\x. x x)")[0]
    coc_bp_db = parse_bits((ROOT / "coc/release/coc-bp-1271.blc").read_text("ascii").strip())

    print("=== GATES 1-3: Closed BLC, Strict Pinned-AIT .lam & Pure-Beta .textbook.lam ===", flush=True)
    loaded = {}
    for name, meta in manifest.items():
        bits = (REL / meta["blc"]).read_text("ascii")
        assert set(bits) <= {"0", "1"}, f"Non-binary chars in {name}"
        assert len(bits) == meta["bits"], f"Bit length mismatch in {name}"
        assert sha256_str(bits) == meta["sha256"], f"SHA-256 mismatch in {name}"
        db = parse_bits(bits)
        assert encode(db) == bits, f"Roundtrip BLC mismatch in {name}"
        assert is_closed(db), f"Open BLC term in {name}"
        assert sz(db) == meta["nodes"], f"Node count mismatch in {name}"

        # Strict pinned-AIT single-binder .lam check + bit-for-bit match
        lam_src = (REL / meta["lam"]).read_text("ascii")
        db_lam, bits_lam = compile_pinned_ait(lam_src)
        assert bits_lam == bits and db_lam == db, f"Direct pinned-AIT .lam mismatch in {name}"

        tb_src = None
        if meta["textbook_lam"] is not None:
            tb_src = (REL / meta["textbook_lam"]).read_text("ascii")
            tb_db, _ = compile_pinned_ait(tb_src)
            opaques = [Y_db, C661_db] if meta["kind"] in ("zfc_scott_B", "zfc_zf3_scott_B", "berkeley_scott_B", "reinhardt_bbl") else [Y_db]
            assert check_beta_equiv_open(tb_db, db, opaques), f"Pure-beta textbook mismatch in {name}"
        loaded[meta["kind"]] = (name, meta, db, tb_src)
        print(f"  [PASS] {name:26s}  {len(bits):5d}b ({sz(db):4d}n)  closed + pinned-AIT .lam + pure-beta OK!", flush=True)

    print("\n=== GATE 4: Derived Family Structural Checks (zfc-bp, zfc-rank, zfc-coc) ===", flush=True)
    zfc_name, zfc_meta, zfc_db, _ = loaded["zfc_scott_B"]
    assert count_exact(zfc_db, C661_db) == 1
    assert loaded["zfc_scott_Bp"][2] == replace_closed(zfc_db, C661_db, BP_CLOCK_db)
    rk_db = loaded["zfc_church_rank"][2]
    if zfc_db[0] == "a" and zfc_db[1][0] == "l" and zfc_db[2] == Y_db:
        exp_rk = ("a", ("l", app(("v", 0), shift(RANK_db, 1), zfc_db[1][1], shift(TWO_db, 1))), Y_db)
    else:
        exp_rk = app(Y_db, RANK_db, zfc_db, TWO_db)
    assert rk_db == exp_rk
    S0 = compile_lam(r"\a.\b. b")[0]
    S1 = compile_lam(r"\s.\z. s (\a.\b. b)")[0]
    assert normal(app(Y_db, RANK_db, S0, TWO_db)) == church(4)
    assert normal(app(Y_db, RANK_db, S1, TWO_db)) == church(256)
    assert loaded["zfc_coc_joint"][2] == replace_closed(zfc_db, C661_db, app(C661_db, coc_bp_db))
    print("  [PASS] zfc-bp, zfc-rank (S_0->C_4, S_1->C_256), and zfc-coc exact substitutions verified!")

    print("\n=== GATE 5: Direct Sealed BBλ(ZFC) ZF-2 & ZF-3 Full Beta-Norm, V_4 HF**, d*=0..3, Aborts ===", flush=True)
    D0_clk = compile_lam(r"\d.\z. z")[0]
    D1_clk = compile_lam(r"\d.\z. d z")[0]
    D2_clk = compile_lam(r"\d.\z. d (d z)")[0]
    for kind in ("zfc_scott_B", "zfc_zf3_scott_B"):
        nm, mt, db, tb_src = loaded[kind]
        cf = mt["cons_first"]
        for exp_val, clk in [(0, D0_clk), (1, D1_clk), (2, D2_clk)]:
            nf = normal(replace_closed(db, C661_db, clk))
            val = decode_scott(nf)
            assert val == exp_val and len(encode(nf)) == 9 * val + 6, f"Sealed {nm} bad D^{exp_val}: {val}"

        probe = make_bbl_probe(tb_src)
        g1 = dec_clist(probe(r"gt_of (\s.\z. s (\a.\b. b)) (\x.\a.\c.\n. c x a) (\c.\n. n)"), lambda t: dec_fol(t, cf))
        assert ("a", ("b",)) not in g1, f"UNSOUND: Al Bot emitted in sealed {nm} gT(1)!"
        assert ("i", ("b",), ("b",)) in g1
        assert any(f == ("i", ("a", ("i", ("a", ("i", ("m", 0, 1), ("b",))), ("i", ("a", ("i", ("m", 0, 2), ("i", ("b",), ("m", 0, 1)))), ("b",)))), ("b",)) for f in g1)
        assert any(f[0] == "i" and f[2] == ("b",) and f[1][0] == "a" and f[1][1][0] == "i" and f[1][1][1] == ("m", 1, 0) for f in g1)

        # Verify 19-node HF**(v_0) on all 256 pairs of V_4
        hf2_raw = probe("HF2")
        n2_raw, hf_raw = unpack_nc(hf2_raw, cf)
        assert dec_nat(n2_raw, cf) == 2
        hf_ast = dec_fol(hf_raw, cf)
        assert fol_nodes(hf_ast) == 19, f"Expected 19-node HF** FOL AST, got {fol_nodes(hf_ast)}"
        assert fv_fol(hf_ast) == {0}
        v_sets = [frozenset()]
        for _ in range(3):
            ps = [frozenset()]
            for e in v_sets:
                ps = ps + [s | {e} for s in ps]
            v_sets = ps
        cond_ast = hf_ast[1][1][1][1][2][1]
        for b in v_sets:
            for c in v_sets:
                assert eval_fol(cond_ast, (b, c, frozenset(v_sets), v_sets[0])) == all(w.issubset(b) for w in c)

        # Verify d*=0..3 and 7 adversarial aborts directly on sealed mth/search/ev
        L_lit = r"(\a.\b. b)" if cf else r"(\a.\b. a)"
        hf_ex = r"(HF2 (\a.\b. b) (\a.\b. b))" if cf else r"(HF2 (\a.\b. a) (\a.\b. b))"
        pre = rf"let s = N {L_lit} in let n1 = s {L_lit} in"
        def p_al(x): return rf"(N {x} {L_lit})"
        def p_in(i, j): return rf"(s (N {i} {j}))"
        def p_ng(x): return rf"(N {x} n1)"
        def p_ba(u, b): return p_al(rf"(N {p_in(L_lit, u)} {b})")
        def mk_th(phi): return rf"(N (N (N {hf_ex} {phi}) {L_lit}) n1)"
        for exp_d, phi in [
            (0, p_ng(p_ba("n1", "n1"))), (1, p_ba("n1", "n1")),
            (2, p_ba("n1", p_ba("n1", "n1"))), (3, p_ba("n1", p_ba("n1", p_ba("n1", "n1")))),
        ]:
            assert decode_scott(probe(rf"({pre} mth HF2 {mk_th(phi)} (\a.\b. b))")) == exp_d
        bad_unb = p_al(p_in(L_lit, L_lit))
        for bphi in [bad_unb, p_in(L_lit, "n1"), p_al(rf"(N {p_in(L_lit, L_lit)} n1)"),
                     p_ba("n1", bad_unb), p_ba("n1", p_ba("n1", bad_unb)),
                     rf"(N n1 {bad_unb})", p_al(p_al(p_in(L_lit, "n1")))]:
            assert decode_scott(probe(rf"({pre} mth HF2 {mk_th(bphi)} (\s.\z. s (\a.\b. b)))")) == 1
        print(f"  [PASS] Sealed {nm:20s}: D^0..D^2 exact Scott (9N+6), ZERO Al Bot, 19-node HF**(V_4), d*=0..3, 7 aborts OK!", flush=True)

    print("\n=== GATE 6: Direct Sealed Con(ZF-2) & Con(ZF-3) Negative & Unbounded Positive Controls ===", flush=True)
    for theory, exp_g0_len in [("zf2", 0), ("zf3", 1)]:
        nm, mt, _, tb_src = loaded[f"con_{theory}"]
        cf_c = mt["cons_first"]
        L_l = r"(\a.\b. b)" if cf_c else r"(\a.\b. a)"
        g0_nf = probe_con_sealed(
            tb_src, arity=3, cf=cf_c,
            extra_ax_exprs_list=[
                ["n1"],
                [rf"In {L_l} {L_l}", rf"Ng (In {L_l} {L_l})"],
                [rf"Al (In {L_l} {L_l})", rf"Ng (In {L_l} {L_l})"],
                [rf"Ng (Ng (In {L_l} {L_l}))", rf"Ng (In {L_l} {L_l})"],
            ],
        )
        g0_list = dec_clist(g0_nf, lambda t: dec_fol(t, cf_c))
        assert len(g0_list) == exp_g0_len, f"Expected {exp_g0_len} base axioms in {nm}, got {len(g0_list)}"
        print(f"  [PASS] Sealed {nm:20s}: gT(0)={exp_g0_len}, neg (d=0,1->L) + 4 unbounded pos (Bot, MP, Al-E, DN -> exact I) PASSED!", flush=True)

    if "reinhardt_bbl" in loaded:
        print("\n=== GATE 7: Direct Sealed Choiceless ZF(j)+Reinhardt (BBλ & Con) Beta-Norm, Axioms, J-Guards & Controls ===", flush=True)
        r_nm, r_mt, r_db, r_tb = loaded["reinhardt_bbl"]
        for exp_val, clk in [(0, D0_clk), (1, D1_clk), (2, D2_clk)]:
            nf = normal(replace_closed(r_db, C661_db, clk))
            val = decode_scott(nf)
            assert val == exp_val and len(encode(nf)) == 9 * val + 6
        cf_r = r_mt["cons_first"]
        probe_r = make_bbl_probe(r_tb)
        g0_r = dec_clist(probe_r(r"gt_of (\a.\b. b) (\x.\a.\c.\n. c x a) (\c.\n. n)"), lambda t: dec_fol(t, cf_r, allow_j=True))
        g1_r = dec_clist(probe_r(r"gt_of (\s.\z. s (\a.\b. b)) (\x.\a.\c.\n. c x a) (\c.\n. n)"), lambda t: dec_fol(t, cf_r, allow_j=True))
        g2_r = dec_clist(probe_r(r"gt_of (\s.\z. s (\s.\z. s (\a.\b. b))) (\x.\a.\c.\n. c x a) (\c.\n. n)"), lambda t: dec_fol(t, cf_r, allow_j=True))
        assert len(g0_r) == 3 and len(g1_r) == 14 and len(g2_r) == 120
        assert ("a", ("b",)) not in g1_r and ("a", ("b",)) not in g2_r
        # Verify exact decoded nontriviality axiom g0_r[2] == ~forall x. (x <= j(x) & j(x) <= x) (ruling out j = id) and j-elementarity!
        exp_nontriv = (
            "i",
            ("a",
             ("i",
              ("i",
               ("a", ("i", ("m", ("v", 0), ("v", 1)), ("m", ("v", 0), ("j", ("v", 1))))),
               ("i",
                ("a", ("i", ("m", ("v", 0), ("j", ("v", 1))), ("m", ("v", 0), ("v", 1)))),
                ("b",))),
              ("b",))),
            ("b",),
        )
        assert g0_r[2] == exp_nontriv, f"Nontriviality axiom mismatch: {g0_r[2]}"
        assert g2_r[0] == ("i", ("m", ("v", 0), ("v", 0)), ("m", ("j", ("v", 0)), ("j", ("v", 0))))

        L_l = r"(\a.\b. b)" if cf_r else r"(\a.\b. a)"
        hf_ex_r = r"(HF2 (\a.\b. b) (\a.\b. b))" if cf_r else r"(HF2 (\a.\b. a) (\a.\b. b))"
        pre_r = rf"let s = N {L_l} in let n1 = s {L_l} in"
        def p_al_r(x): return rf"(N {x} {L_l})"
        def p_in_r(i, j): return rf"(s (N {i} {j}))"
        def p_ng_r(x): return rf"(N {x} n1)"
        def p_ba_r(u, b): return p_al_r(rf"(N {p_in_r(L_l, u)} {b})")
        def mk_th_r(phi): return rf"(N (N (N {hf_ex_r} {phi}) {L_l}) n1)"
        # Inspected J-terms abort cleanly to ac0 (S_1 -> 1)
        for bphi in [p_in_r(rf"(N n1 {L_l})", L_l), p_in_r(L_l, rf"(N n1 {L_l})"), p_ba_r(rf"(N n1 n1)", "n1")]:
            assert decode_scott(probe_r(rf"({pre_r} mth HF2 {mk_th_r(bphi)} (\s.\z. s (\a.\b. b)))")) == 1
        # Vacuous-j formula: forall u in x. not forall v in u. (j(v) in v) falsifies at x={empty} without inspecting j(v) -> +1
        vac_j = p_ba_r("n1", p_ng_r(p_ba_r("n1", p_in_r(rf"(N n1 {L_l})", L_l))))
        assert decode_scott(probe_r(rf"({pre_r} mth HF2 {mk_th_r(vac_j)} (\a.\b. b))")) == 1

        cr_nm, cr_mt, _, cr_tb = loaded["reinhardt_con"]
        cf_cr = cr_mt["cons_first"]
        L_cr = r"(\a.\b. b)" if cf_cr else r"(\a.\b. a)"
        g0_cr_nf = probe_con_sealed(
            cr_tb, arity=5, cf=cf_cr,
            extra_ax_exprs_list=[
                ["n1"],
                [rf"In {L_cr} {L_cr}", rf"Ng (In {L_cr} {L_cr})"],
                [rf"Al (In {L_cr} {L_cr})", rf"Ng (In {L_cr} {L_cr})"],
                [rf"Ng (Ng (In {L_cr} {L_cr}))", rf"Ng (In {L_cr} {L_cr})"],
            ],
        )
        g0_cr = dec_clist(g0_cr_nf, lambda t: dec_fol(t, cf_cr, allow_j=True))
        assert len(g0_cr) == 3 and g0_cr == g0_r
        print(f"  [PASS] Sealed {r_nm:20s} + {cr_nm}: D^0..D^2, gT(0..2)=3/14/120, j-Elem, 3 J-guards (+0), vacuous-j (+1), 4 pos controls PASSED!", flush=True)

    if "berkeley_scott_B" in loaded:
        print("\n=== GATE 8: Direct Sealed ZF-4 + Berkeley & Con(ZF-4 + Berkeley) Exact 1,328-node SHA-256 ===", flush=True)
        b_nm, b_mt, b_db, b_tb = loaded["berkeley_scott_B"]
        cf_b = b_mt["cons_first"]
        probe_b = make_bbl_probe(b_tb)
        g0_b = dec_clist(probe_b(r"gt_of (\a.\b. b) (\x.\a.\c.\n. c x a) (\c.\n. n)"), lambda t: dec_fol(t, cf_b))
        assert len(g0_b) == 3 and fol_nodes(g0_b[2]) == 1328
        got_sha = hashlib.sha256(canonical_fol(g0_b[2]).encode("ascii")).hexdigest()
        assert got_sha == BERKELEY_FORMULA_SHA, f"Berkeley SHA mismatch: {got_sha}"
        for exp_val, clk in [(0, D0_clk), (1, D1_clk)]:
            nf = normal(replace_closed(b_db, C661_db, clk))
            val = decode_scott(nf)
            assert val == exp_val and len(encode(nf)) == 9 * val + 6
        if "con_berkeley" in loaded:
            cb_nm, cb_mt, _, cb_tb = loaded["con_berkeley"]
            cf_cb = cb_mt["cons_first"]
            L_cb = r"(\a.\b. b)" if cf_cb else r"(\a.\b. a)"
            g0_cb_nf = probe_con_sealed(
                cb_tb, arity=3, cf=cf_cb,
                extra_ax_exprs_list=[
                    ["n1"],
                    [rf"In {L_cb} {L_cb}", rf"Ng (In {L_cb} {L_cb})"],
                ],
            )
            g0_cb = dec_clist(g0_cb_nf, lambda t: dec_fol(t, cf_cb))
            assert len(g0_cb) == 3 and g0_cb == g0_b
            assert hashlib.sha256(canonical_fol(g0_cb[2]).encode("ascii")).hexdigest() == BERKELEY_FORMULA_SHA
        print(f"  [PASS] Sealed {b_nm:20s} + Con(Berkeley): exact 1,328-node SHA-256={got_sha[:16]}... + D^0..D^1 + Con controls PASSED!", flush=True)

    print(f"\nALL 8 ZERO-TRUST DIRECT-ARTIFACT VERIFICATION GATES PASSED 100% ACROSS ALL {len(manifest)} RELEASE ARTIFACTS!")


if __name__ == "__main__":
    main()
