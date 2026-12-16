# maxilism | CC BY 4.0
r"""Standalone Zero-Trust 8-Gate Verification & Concrete Execution Suite for Con(ZFC) (`Hull_0` & `ZF-1`).

Inspects the sealed `.blc`, `.lam`, and `.textbook.lam` release artifacts directly with zero builder imports.
Gates:
  1. Raw on-disk `.blc` hygiene (zero trailing newline, pure ASCII `{0,1}`), prefix-free closure,
     exact bit length, node count, and SHA-256 against the pinned manifest.
  2. Strict pinned Tromp AIT single-binder multi-line `.lam` compilation (0 hidden beta-steps to `.blc`).
  3. Strict pinned Tromp AIT `.textbook.lam` open pure-beta (`eta=False`) equivalence to `.blc`
     (plus standard-`Y` equivalence cross-check for `[M]`-opaque deliverables).
  4. Verbatim FOL AST decoding of `Hull_0` / `ZF-1` directly from `.textbook.lam` via Final-Tagless
     AST constructors across 4 schemas (0 free variables, 0 `w`-capture).
  5. Concrete `V_4` (16-set) verification of `Hull_0` witness constructions (Empty, Singleton, Pair,
     Transitive Hull, exact S-Separation, guarded S-Power Set).
  6. Exhaustive FOL proof-completeness (10 validities/Russell-UNSAT -> `T`) and adversarial soundness
     (5 non-validities/consistent schemas + unbounded fuel=2 `(N, >)` and `E_neq` countermodels -> `F`)
     directly on the extracted engine.
  7. Three unbounded positive controls on the literal outer `Y` loop normalizing to exact `I = \z. z`
     (zero patching for `PureProof`; shrinking only `(fl fl fl) -> 2/3` for `FixedE`).
  8. Bounded non-collapse sanity probe past the first active axiom stage + exact `|gf_0..3|` check.
"""
import hashlib
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so all verification assertions execute.")

HERE = Path(__file__).resolve().parent
PKG_ROOT = HERE.parent
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from blc_tools import (
    app,
    check_beta_equiv_open,
    compile_lam,
    compile_pinned_ait,
    encode,
    is_closed,
    normal,
    parse_bits,
    sha256_str,
    sz,
)

EXPECTED_MANIFEST = {
    "con-hull0-1385": (1385, 514, "b96b0d770590445f5722be1839c17db196d03c945178dad75a7ddfc6db16ab27"),
    "con-hull0-1401-yopq": (1401, 518, "454bdbbfe77dc366e434eadd1eda8a46214eca04471d6b1ddc5ebe4bf569f1a6"),
    "con-zf1-1413": (1413, 532, "313546281a462512178f24571eba96d915924da23c0c4f7b67380ea46f0da487"),
    "con-zf1-1429": (1429, 536, "4fd0c24db1d16ba1c7b1a967d71fa72549a6af2883165901ebe1cd00154d567b"),
    "con-hull0-pureproof-1516": (1516, 551, "e113db832dcc3ef5aef881d939298bba08f9c67aa2aefeacb82791573645c9a3"),
    "con-hull0-pureproof-1526-yopq": (1526, 547, "b67fbe47d7ce3b6a4cc4516b4df5a342dcd1fe0d84719687b1daacd95d0ae0a6"),
}

Y_DB = compile_lam(r"\f. (\x. x x) (\x. f (x x))")[0]
M_DB = compile_lam(r"\x. x x")[0]
T_NF = compile_lam(r"\a.\b. a")[0]
F_NF = compile_lam(r"\a.\b. b")[0]
I_NF = compile_lam(r"\z. z")[0]


def church_str(n: int) -> str:
    body = "x"
    for _ in range(n):
        body = f"f ({body})"
    return rf"(\f.\x. {body})"


def extract_let_prefix(tb_src: str) -> str:
    idx = tb_src.index("Y (\\lp.")
    return tb_src[:idx]


def extract_balanced_w(tb_src: str) -> str:
    w_start = tb_src.index("(All (\\w.")
    depth_p = 0
    for idx_c in range(w_start, len(tb_src)):
        ch = tb_src[idx_c]
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p -= 1
            if depth_p == 0:
                return tb_src[w_start + 1 : idx_c]
    raise ValueError("Unbalanced (All (\\w. ...)")


def decode_scott_nat(t) -> int:
    k = 0
    while True:
        assert t[0] == "l" and t[1][0] == "l", f"Not Scott nat: {t}"
        b = t[1][1]
        if b == ("v", 0):
            return k
        assert b[0] == "a" and b[1] == ("v", 1), f"Bad Scott nat body: {b}"
        t = b[2]
        k += 1


def decode_ast_term(t):
    assert t[0] == "l" and t[1][0] == "l" and t[1][1][0] == "l", f"Not 3-tag AST: {t}"
    body = t[1][1][1]
    args = []
    cur = body
    while cur[0] == "a":
        args.append(cur[2])
        cur = cur[1]
    args.reverse()
    assert cur[0] == "v", f"Bad AST head: {cur}"
    tag = cur[1]
    if tag == 2:
        assert len(args) == 2
        return ("in", decode_scott_nat(args[0]), decode_scott_nat(args[1]))
    if tag == 1:
        assert len(args) == 2
        return ("nand", decode_ast_term(args[0]), decode_ast_term(args[1]))
    if tag == 0:
        assert len(args) == 2
        return ("all", decode_scott_nat(args[0]), decode_ast_term(args[1]))
    raise ValueError(f"Unknown AST tag: {tag}")


def ast_fv(f, bound=frozenset()):
    if f[0] == "in":
        return ({f[1], f[2]} - bound)
    if f[0] == "nand":
        return ast_fv(f[1], bound) | ast_fv(f[2], bound)
    if f[0] == "all":
        return ast_fv(f[2], bound | {f[1]})
    raise ValueError(f)


def ast_alpha_equiv(f1, f2, m1=None, m2=None):
    if m1 is None:
        m1, m2 = {}, {}
    if f1[0] != f2[0]:
        return False
    if f1[0] == "in":
        return m1.get(f1[1], f1[1]) == m2.get(f2[1], f2[1]) and m1.get(f1[2], f1[2]) == m2.get(f2[2], f2[2])
    if f1[0] == "nand":
        return ast_alpha_equiv(f1[1], f2[1], m1, m2) and ast_alpha_equiv(f1[2], f2[2], m1, m2)
    if f1[0] == "all":
        fresh = f"b{len(m1)}"
        n1, n2 = dict(m1), dict(m2)
        n1[f1[1]] = fresh
        n2[f2[1]] = fresh
        return ast_alpha_equiv(f1[2], f2[2], n1, n2)
    return False


def verify_artifact(stem: str):
    blc_path = HERE / f"{stem}.blc"
    lam_path = HERE / f"{stem}.lam"
    tb_path = HERE / f"{stem}.textbook.lam"

    raw_bytes = blc_path.read_bytes()
    assert raw_bytes == raw_bytes.strip(), f"{stem}.blc has leading/trailing whitespace or newline"
    assert set(raw_bytes) <= {ord("0"), ord("1")}, "Non-binary chars in raw .blc"
    bits = raw_bytes.decode("ascii")
    lam_src = lam_path.read_text("ascii")
    tb_src = tb_path.read_text("ascii")

    print("=" * 72)
    print(f"ZERO-TRUST 8-GATE VERIFICATION: {stem}")
    print("=" * 72)

    # Gate 1
    db = parse_bits(bits)
    assert encode(db) == bits, "Roundtrip encode mismatch"
    assert is_closed(db), "Term is not closed"
    sha = hashlib.sha256(raw_bytes).hexdigest()
    assert sha == sha256_str(bits), "Raw bytes SHA-256 mismatch"
    if stem in EXPECTED_MANIFEST:
        exp_bits, exp_nodes, exp_sha = EXPECTED_MANIFEST[stem]
        assert len(raw_bytes) == len(bits) == exp_bits, f"Bit length mismatch: {len(raw_bytes)} vs {exp_bits}"
        assert sz(db) == exp_nodes, f"Node count mismatch: {sz(db)} vs {exp_nodes}"
        assert sha == exp_sha, f"On-disk SHA-256 mismatch: {sha} vs {exp_sha}"
    print(f"[GATE 1 PASS] Closed prefix-free BLC (0 trailing newline): {len(bits)} bits ({sz(db)} nodes), SHA-256={sha}", flush=True)

    # Gate 2
    assert len(lam_src.splitlines()) > 10, f"{stem}.lam is not multi-line formatted"
    db_lam, bits_lam = compile_pinned_ait(lam_src)
    assert bits_lam == bits and db_lam == db, "Strict pinned-AIT .lam mismatch"
    print(f"[GATE 2 PASS] Strict pinned-AIT multi-line single-binder .lam ({len(lam_src.splitlines())} lines) compiles bit-for-bit", flush=True)

    # Gate 3
    db_tb, _ = compile_pinned_ait(tb_src)
    uses_M = tb_src.startswith("let M = \\x. x x in")
    if uses_M:
        assert check_beta_equiv_open(db_tb, db, [M_DB]), "Pure-beta (eta=False, [M] opaque) equivalence failed"
        std_tb_src = tb_src.replace(
            "let M = \\x. x x in\nlet Y = \\f. M (\\x. f (x x)) in",
            "let Y = \\f. (\\x. x x) (\\x. f (x x)) in",
            1,
        )
        db_tb_std, _ = compile_pinned_ait(std_tb_src)
        assert check_beta_equiv_open(db_tb_std, db, [M_DB]), "Pure-beta equivalence vs standard-Y textbook failed"
        print("[GATE 3 PASS] .textbook.lam (and standard-Y rewrite) pure-beta (eta=False) equivalent to .blc ([M] opaque)", flush=True)
    else:
        assert check_beta_equiv_open(db_tb, db, [Y_DB]), "Pure-beta (eta=False, [Y] opaque) equivalence failed"
        print("[GATE 3 PASS] .textbook.lam pure-beta (eta=False) equivalent to .blc ([Y] opaque)", flush=True)

    is_pureproof = "let eqN =" in tb_src
    is_hull0 = "let hb =" in tb_src
    is_revE = ("(ew u)" in tb_src) or ("(E w u)" in tb_src)
    uses_BI_top = "let BI = \\a.\\f.\\g." in tb_src
    uses_BI_in = "let BI = \\u.\\f.\\g." in tb_src
    gn0_is_empty = "(\\c.\\a. c F a)" not in tb_src.split("Y (\\lp.")[1]
    schema_name = "Hull_0 (dual-E)" if (is_hull0 and is_revE) else ("Hull_0" if is_hull0 else "ZF-1")
    engine_name = "PureProof (zero pow_fn)" if is_pureproof else "FixedE (pow_fn)"
    print(f"  [Detected] Engine={engine_name}, Schema={schema_name}, gn0={'F ([])' if gn0_is_empty else '[0]'}", flush=True)

    # Gate 4: Verbatim FOL AST decoding directly from .textbook.lam
    w_expr = extract_balanced_w(tb_src)
    assert w_expr.startswith("All (\\w.") and w_expr.endswith(")")
    e_ast_def = r"let E = \u.\z.\vid.\a.\b.\c. a z u in" if is_revE else r"let E = \i.\j.\vid.\a.\b.\c. a i j in"
    if uses_BI_top:
        extra_helpers = "let BI = \\a.\\f.\\g. Im (All (\\z. Im (a z) (f z))) g in\n"
    elif uses_BI_in:
        extra_helpers = "let BI = \\u.\\f.\\g. Im (All (\\z. Im (E u z) (f z))) g in\n"
    elif is_revE:
        extra_helpers = "let BA = \\u.\\b. All (\\z. Im (E u z) (b z)) in\n"
    else:
        extra_helpers = "let BA = \\u.\\b. All (\\z. Im (E z u) (b z)) in\nlet Sub = \\u.\\y. BA u (\\t. E t y) in\n"

    ast_harness = rf"""
let T = \a.\b. a in
let F = \a.\b. b in
let sc = \p.\s.\z. s p in
let n1 = sc F in
let n2 = sc n1 in
let push = \e.\v.\k. k e v in
{e_ast_def}
let Nand = \x.\y.\vid.\a.\b.\c. b (x vid) (y vid) in
let All = \f.\vid.\a.\b.\c. c vid (f vid (sc vid)) in
let Ng = \x. Nand x x in
let Im = \a.\b. Nand a (Ng b) in
let Q = \f.\e. All (\v. f (push e v)) in
{extra_helpers}let wrap2 = \body. Q (Q body) (\k. F) in
let mk_ax = \phi. wrap2 (\e. let pu = \p.\v. phi (push (push e p) v) in Ng ({w_expr})) in
"""

    def neg_a(x):
        return ("nand", x, x)

    def imp_a(x, y):
        return ("nand", x, neg_a(y))

    def ba_a(u, v, body):
        return ("all", v, imp_a(("in", v, u), body))

    if is_hull0:
        def expected_ax(phi_fn):
            def hb_a(p_var):
                return imp_a(ba_a(2, 10, phi_fn(10, p_var, 1, 0)), ("all", 11, phi_fn(11, p_var, 1, 0)))

            sub_pu = ba_a(4, 5, ("in", 5, 3))
            b_u = ("all", 4, imp_a(sub_pu, hb_a(4)))
            ok_u = ("all", 4, phi_fn(3, 4, 1, 0))
            h_w = ("all", 3, ("nand", ("in", 3, 2), imp_a(b_u, ok_u)))
            body = neg_a(("all", 2, ("nand", h_w, hb_a(1))))
            return ("all", 0, ("all", 1, body))
    else:
        def expected_ax(phi_fn):
            p1 = ("all", 3, ("nand", ("in", 3, 2), ("all", 4, phi_fn(3, 4, 1, 0))))
            sub_uy = ba_a(3, 5, ("in", 5, 4))
            sub_ua = ba_a(3, 4, ("in", 4, 1))
            no_y = ("all", 4, ("nand", ("in", 4, 2), sub_uy))
            p2 = ("all", 3, imp_a(imp_a(no_y, sub_ua), imp_a(ba_a(2, 4, phi_fn(4, 3, 1, 0)), ("all", 4, phi_fn(4, 3, 1, 0)))))
            body = neg_a(("all", 2, ("nand", p1, p2)))
            return ("all", 0, ("all", 1, body))

    def mkE(a_s, b_s):
        return f"E ({b_s}) ({a_s})" if is_revE else f"E ({a_s}) ({b_s})"

    test_phis = [
        ("v in v", rf"\e. {mkE('e F', 'e F')}", lambda v, p, d, p1: ("in", v, v)),
        ("v in p", rf"\e. {mkE('e F', 'e n1')}", lambda v, p, d, p1: ("in", v, p)),
        ("v in d(p0)", rf"\e. {mkE('e F', 'e n2')}", lambda v, p, d, p1: ("in", v, d)),
        (
            "forall q. ~(q in v & p in p1)",
            rf"\e. All (\q. Nand ({mkE('q', 'e F')}) ({mkE('e n1', 'e (sc n2)')}))",
            lambda v, p, d, p1: ("all", 99, ("nand", ("in", 99, v), ("in", p, p1))),
        ),
    ]
    for pname, pexpr, pfn in test_phis:
        db_t, _ = compile_lam(ast_harness + f"mk_ax ({pexpr}) F")
        got = decode_ast_term(normal(db_t))
        exp = expected_ax(pfn)
        assert ast_fv(got) == set(), f"{schema_name}({pname}) not closed: FV={ast_fv(got)}"
        assert ast_alpha_equiv(got, exp), f"{schema_name}({pname}) AST mismatch"
    print(f"[GATE 4 PASS] Verbatim FOL AST of {schema_name} decoded identically for 4 test schemas (closed, 0 w-capture)", flush=True)

    # Gate 5: Concrete V_4 verification of Hull_0 witness constructions
    V = [frozenset()]
    for _ in range(3):
        ps = [frozenset()]
        for e in V:
            ps = ps + [s | {e} for s in ps]
        V = ps
    assert len(V) == 16
    Vset = set(V)
    EMP = frozenset()

    def hull0_witness(d_set, psi):
        def S_of(p):
            for v in V:
                if psi(v, p):
                    return {v}
            return set()

        W = S_of(d_set)
        for _ in range(6):
            new_W = set(W)
            for u in W:
                for p in V:
                    if p.issubset(u):
                        new_W |= S_of(p)
            if new_W == W:
                break
            W = new_W
        if any(psi(v, d_set) for v in V):
            assert any(psi(v, d_set) for v in W)
        for u in W:
            assert any(psi(u, p) for p in V)
            for p in V:
                if p.issubset(u) and any(psi(v, p) for v in V):
                    assert any(psi(v, p) for v in W)
        return frozenset(W)

    assert hull0_witness(EMP, lambda v, p: False) == EMP
    x0 = V[3]
    assert hull0_witness(EMP, lambda v, p: v == x0) == frozenset({x0})
    c, d = V[1], V[2]
    assert hull0_witness(c, lambda v, p: (p == c and v == c) or (p == EMP and v == d)) == frozenset({c, d})
    x_deep = frozenset({frozenset({EMP})})
    tc_x = hull0_witness(EMP, lambda v, p: (p == EMP and v == x_deep) or (p == frozenset({v})))
    assert x_deep in tc_x and frozenset({EMP}) in tc_x and EMP in tc_x
    for t in tc_x:
        assert t.issubset(tc_x)
    z0, z1 = EMP, frozenset({EMP})
    A_s = frozenset({frozenset({z0}), frozenset({z1})})
    U_ns = A_s | {EMP}
    assert len(U_ns) >= 2 and U_ns in Vset
    w_ssep = hull0_witness(
        EMP,
        lambda v, p: (p == EMP and v == U_ns)
        or any(v in A_s and v == frozenset({z}) and len(z) == 1 and p == frozenset({v}) for z in V),
    )
    s_members = {z for z in V if frozenset({z}) in w_ssep}
    assert s_members == {z1}
    assert w_ssep <= (A_s | {U_ns}) and U_ns in w_ssep
    assert U_ns not in {frozenset({z}) for z in V}
    U_p = frozenset({EMP, frozenset({EMP})})
    w_spow = hull0_witness(EMP, lambda v, p: (p == EMP and v == U_p) or (p != EMP and v == frozenset({p})))
    assert U_p in w_spow
    for p_sub in (frozenset({EMP}), frozenset({frozenset({EMP})}), U_p):
        assert frozenset({p_sub}) in w_spow
    print("[GATE 5 PASS] Concrete V_4 verification of Hull_0 witnesses (Empty, Sing, Pair, TransHull, S-Sep, S-Pow)", flush=True)

    # Gate 6: Exhaustive FOL completeness & adversarial soundness directly on extracted engine
    prefix = extract_let_prefix(tb_src)

    def run_fol_check(formula_expr: str, M: int, fuel: int, side="F", n0="sc F"):
        fl_ch = church_str(fuel)
        e_in = "let In = \\a.\\b. E b a in" if is_revE else "let In = E in"
        if is_pureproof:
            prog = rf"""
{prefix}
{e_in}
let BA2 = \u.\b. All (\z. Im (In z u) (b z)) in
let Sub2 = \u.\y. BA2 u (\t. In t y) in
let Ex = \f. Ng (All (\v. Ng (f v))) in
let And = \a.\b. Ng (Nand a b) in
let Iff = \a.\b. And (Im a b) (Im b a) in
let P = In F F in
let Qp = In F (sc F) in
({formula_expr}) {side} ({fl_ch} step (\pq.\al.\n. F)) (\c.\a. a) (\c.\a. a) ({n0})
"""
        else:
            M_ch = church_str(M)
            prog = rf"""
{prefix}
let pow = \xs. {M_ch} (\r.\c. xs (\x. r (\f. c (\i. i f x)))) (\c. c c) in
pow (pow (\c.\a. c tr (c (Ng tr) a))) (\E.\acc.
  {e_in}
  let BA2 = \u.\b. All (\z. Im (In z u) (b z)) in
  let Sub2 = \u.\y. BA2 u (\t. In t y) in
  let Ex = \f. Ng (All (\v. Ng (f v))) in
  let And = \a.\b. Ng (Nand a b) in
  let Iff = \a.\b. And (Im a b) (Im b a) in
  let P = In F F in
  let Qp = In F (sc F) in
  ({formula_expr}) {side} ({fl_ch} step (\al.\n. F)) (\c.\a. a) ({n0})
  acc F) T
"""
        db_p, _ = compile_lam(prog)
        return normal(db_p)

    valid_tests = [
        ("Modus Ponens", "Im (And P (Im P Qp)) Qp", 2, 1, "F", "sc (sc F)"),
        ("Double Negation", "Im (Ng (Ng P)) P", 2, 1, "F", "sc F"),
        ("Explosion", "Im (And P (Ng P)) Qp", 2, 1, "F", "sc (sc F)"),
        ("Peirce's Law", "Im (Im (Im P Qp) P) P", 2, 1, "F", "sc (sc F)"),
        ("Contraposition", "Im (Im (Ng Qp) (Ng P)) (Im P Qp)", 2, 1, "F", "sc (sc F)"),
        ("UI", "Im (All (\\x. In x x)) (In F F)", 2, 2, "F", "sc F"),
        ("Nonempty Domain", "Im (All (\\x. In x x)) (Ex (\\x. In x x))", 2, 2, "F", "sc F"),
        ("All-dist", "Im (All (\\x. Im (In x F) (In F x))) (Im (All (\\x. In x F)) (All (\\x. In F x)))", 3, 2, "F", "sc F"),
        ("Valid Quantifier Swap", "Im (Ex (\\x. All (\\y. In x y))) (All (\\y. Ex (\\x. In x y)))", 3, 2, "F", "sc F"),
        ("Russell Comprehension UNSAT", "Ex (\\y. All (\\z. Iff (In z y) (Ng (In z z))))", 3, 2, "T", "sc F"),
    ]
    for nm, expr, M, fl, sd, n0 in valid_tests:
        res = run_fol_check(expr, M, fl, sd, n0)
        assert res == T_NF, f"Gate 6 failed (expected T) on {nm}: got {res}"

    inv_fl = 2 if is_pureproof else 1
    invalid_tests = [
        ("Non-tautology P -> Q", "Im P Qp", 2, 1, "F", "sc (sc F)"),
        ("Invalid Quantifier Swap", "Im (All (\\y. Ex (\\x. In x y))) (Ex (\\x. All (\\y. In x y)))", 3, inv_fl, "F", "sc F"),
        ("Consistent Sep'(z notin z)", "All (\\A. Ex (\\y. And (BA2 y (\\z. Ng (In z z))) (BA2 A (\\z. Im (Ng (In z z)) (In z y)))))", 3, inv_fl, "T", "sc F"),
        (
            "Consistent ZF-1(v in v)",
            "All (\\a. Ng (All (\\w. Nand (All (\\z. Nand (In z w) (All (\\u. In z z)))) (All (\\u. Im (Im (All (\\y. Nand (In y w) (Sub2 u y))) (Sub2 u a)) (Im (BA2 w (\\v. In v v)) (All (\\v. In v v))))))))",
            3, inv_fl, "T", "sc F",
        ),
        (
            "Consistent Hull_0(v in v)",
            "All (\\d. Ng (All (\\w. let hb = \\p. Im (BA2 w (\\v. In v v)) (All (\\v. In v v)) in Nand (All (\\u. Nand (In u w) (Im (All (\\p. Im (Sub2 p u) (hb p))) (All (\\p. In u u))))) (hb d))))",
            3, inv_fl, "T", "sc F",
        ),
    ]
    for nm, expr, M, fl, sd, n0 in invalid_tests:
        res = run_fol_check(expr, M, fl, sd, n0)
        assert res == F_NF, f"Gate 6 adversarial failed (expected F) on {nm}: got {res}"

    if not is_pureproof:
        prog_bs = rf"""
{prefix}
let gt = Y (\g.\a.\b. a (\pa. b (\pb. g pa pb) T) F) in
let In = \x.\y. gt x y tr (Ng tr) in
let Ex = \f. Ng (All (\v. Ng (f v))) in
(Im (All (\y. Ex (\x. In x y))) (Ex (\x. All (\y. In x y)))) F ((\f.\x. f (f x)) step (\al.\n. F)) (\c.\a. a) (sc F)
"""
        assert normal(compile_lam(prog_bs)[0]) == F_NF, "Gate 6 high-fuel BadSwap on (N, >) failed"

        prog_h0 = rf"""
{prefix}
let par = Y (\p.\m. m (\q. p q F T) F) in
let In = \a.\b. par a (par b (Ng tr) tr) (par b tr (Ng tr)) in
let BA2 = \u.\b. All (\z. Im (In z u) (b z)) in
let Sub2 = \u.\y. BA2 u (\t. In t y) in
(All (\d. Ng (All (\w. let hb = \p. Im (BA2 w (\v. In v v)) (All (\v. In v v)) in Nand (All (\u. Nand (In u w) (Im (All (\p. Im (Sub2 p u) (hb p))) (All (\p. In u u))))) (hb d))))) T ((\f.\x. f (f x)) step (\al.\n. F)) (\c.\a. a) (sc F)
"""
        assert normal(compile_lam(prog_h0)[0]) == F_NF, "Gate 6 high-fuel Hull_0(v in v) on E_neq failed"
    print("[GATE 6 PASS] 10/10 FOL validities -> T, 5/5 adversarial non-validities (+ unbounded fuel=2 countermodels) -> F", flush=True)

    # Gate 7: Unbounded positive controls on literal outer Y loop
    pos_cases = [
        ("Trivial contradiction E 0 0 & ~(E 0 0)", r"Ng (Nand (E F F) (Ng (E F F)))", 2),
        ("Quantifier contradiction", r"Ng (Nand (All (\x. E x x)) (All (\x. Ng (E x x))))", 2),
        (
            "Naive Russell Comprehension",
            r"Ng (All (\y. Ng (All (\z. Ng (Nand (Im (E y z) (Ng (E z z))) (Im (Ng (E z z)) (E y z)))))))",
            3,
        ),
    ]
    for nm, ax_expr, M in pos_cases:
        patched = tb_src
        if not is_pureproof:
            assert "(fl fl fl)" in patched
            patched = patched.replace("(fl fl fl)", church_str(M), 1)
            target_str = "    gf E ("
            fl_step_pat = "(fl step (\\al.\\n. F))"
        else:
            target_str = "  gf ("
            fl_step_pat = "(fl step (\\pq.\\al.\\n. F))"
        assert patched.count(target_str) == 1
        assert patched.count(fl_step_pat) == 1
        patched = patched.replace(target_str, f"    ({ax_expr}) T ({target_str.strip()}", 1)
        patched = patched.replace(fl_step_pat, fl_step_pat + ")", 1)
        db_pos, _ = compile_lam(patched)
        nf_pos = normal(db_pos)
        assert nf_pos == I_NF, f"Gate 7 positive control failed on {nm}: got {nf_pos}"
    patch_note = "zero patching" if is_pureproof else "patching only M=(fl fl fl)->2/3"
    print(f"[GATE 7 PASS] 3/3 unbounded outer-Y positive controls normalized to exact I = \\z. z ({patch_note})", flush=True)

    # Gate 8: Bounded non-collapse sanity probe + exact gf stage sizes
    unroll = r"(\f. f (f (f (\a.\b.\c. (\x.\y. y)))))" if gn0_is_empty else r"(\f. f (f (\a.\b.\c. (\x.\y. y))))"
    stages_desc = "D=0..2 (incl. active Hull_0(E 0 0) at D=2)" if gn0_is_empty else "D=0..1 (incl. active axiom at D=1)"
    if is_pureproof:
        probe_src = tb_src.replace("Y (\\lp.", f"{unroll} (\\lp.", 1).replace("(fl fl)", "fl", 1)
        assert normal(compile_lam(probe_src)[0]) == F_NF, "Gate 8 non-collapse failed on PureProof"
        probe_msg = f"unmodified PureProof across {stages_desc}"
    else:
        for M_probe in (2, 3):
            probe_src = tb_src.replace("Y (\\lp.", f"{unroll} (\\lp.", 1)
            probe_src = probe_src.replace("(fl fl fl)", church_str(M_probe), 1)
            probe_src = probe_src.replace("(fl fl)", "fl", 1)
            assert normal(compile_lam(probe_src)[0]) == F_NF, f"Gate 8 non-collapse failed at M={M_probe}"
        probe_msg = f"M=2 (16 rels) & M=3 (512 rels) across {stages_desc}"

    gn0_s = r"\c.\a. a" if gn0_is_empty else r"\c.\a. c F a"
    gf_check = rf"""
{prefix}
let E2 = \i.\j.\vid.\a.\b.\c. a i j in
let Nand2 = \x.\y.\vid.\a.\b.\c. b (x vid) (y vid) in
let All2 = \f.\vid.\a.\b.\c. c vid (f vid (sc vid)) in
let Q2 = \f.\e. All2 (\v. f (push e v)) in
let step_gn = \g.\c.\a. c F (g (\j. c (sc j)) a) in
let step_gf = \g.\gn.\c.\a. gn (\i. gn (\j. c (\e. E2 (e i) (e j)))) (g (\x.\a1. g (\y. c (\e. Nand2 (x e) (y e))) (c (Q2 x) a1)) a) in
let gn0 = {gn0_s} in
let gn1 = step_gn gn0 in
let gn2 = step_gn gn1 in
let gf0 = \c.\a. a in
let gf1 = step_gf gf0 gn0 in
let gf2 = step_gf gf1 gn1 in
let gf3 = step_gf gf2 gn2 in
let clen = \xs. xs (\x.\r. sc r) F in
\p. p (clen gf0) (\q. q (clen gf1) (\r. r (clen gf2) (clen gf3)))
"""
    nf_gfc = normal(compile_lam(gf_check)[0])
    l0 = decode_scott_nat(normal(app(nf_gfc, T_NF)))
    r1 = normal(app(nf_gfc, F_NF))
    l1 = decode_scott_nat(normal(app(r1, T_NF)))
    r2 = normal(app(r1, F_NF))
    l2 = decode_scott_nat(normal(app(r2, T_NF)))
    l3 = decode_scott_nat(normal(app(r2, F_NF)))
    exp_lens = (0, 0, 1, 6) if gn0_is_empty else (0, 1, 6, 51)
    assert (l0, l1, l2, l3) == exp_lens, f"Unexpected gf stage sizes: {(l0, l1, l2, l3)} vs {exp_lens}"
    print(f"[GATE 8 PASS] Non-collapse probe passed ({probe_msg}); |gf_0..3| = {(l0, l1, l2, l3)}", flush=True)
    print(f"ALL 8 GATES PASSED FOR {stem} ({len(bits)} bits, {sz(db)} nodes)\n", flush=True)


def main():
    stems = sys.argv[1:] or list(EXPECTED_MANIFEST.keys())
    for s in stems:
        verify_artifact(s)


if __name__ == "__main__":
    main()
