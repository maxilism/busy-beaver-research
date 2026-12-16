# maxilism | CC BY 4.0
"""Recover the literal limit HLCB sentence from both operands, check pure-beta equality, and run finite-model tests."""
import ast
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PACKET = HERE.parents[1]
sys.path.insert(0, str(PACKET / "checks"))
import reader_base as base

FORMULA_SHA = "7e4acdce1dcb8c21fe3d52e721da6c43608e19ab0c6d9993ed7334ee0c45213e"
WORKER_SHA = "0ca62e04081caf31a1b1502b3e3a07197121f464d8096a1ef296dfb0b7a3e466"
REFERENCE_SHA = "94bd901fe975b7a87a3fc3dc3913739d85b002d70c6f414736413672477fe427"
OPTIMIZED_SHA = "88becf10709365781359e6ab8117e8b7c6c3125f3f4a409e2a1167b72d26721c"
FORMULA_PATH = (0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1)


def digest(s):
    return sha256(s.encode("ascii")).hexdigest()


def app(f, *args):
    for arg in args:
        f = ("a", f, arg)
    return f


def load_schema():
    return {
        name: (parameters.split(), ast.parse(body, mode="eval").body)
        for name, (parameters, body) in json.loads((HERE / "schema.json").read_text()).items()
    }


def compile_schema(definitions, root_name, root_vars=()):
    def neg(p):
        return ("i", p, ("b",))

    def conj(p, q):
        return neg(("i", p, neg(q)))

    def emit(node, bindings, depth):
        op, args = node.func.id, node.args

        def variable(index):
            return bindings[args[index].id]

        if op in definitions:
            params, body = definitions[op]
            levels = [bindings[arg.id] for arg in args]
            return emit(body, dict(zip(params, levels, strict=True)), depth)
        if op == "Member":
            coordinates = tuple(depth - 1 - variable(i) for i in range(2))
            assert all(0 <= n < depth for n in coordinates)
            return ("m", *coordinates)
        if op in ("Every", "Some", "EveryIn", "SomeIn"):
            body_env = dict(bindings)
            body_env[args[0].id] = depth
            p = emit(args[-1], body_env, depth + 1)
            if op.endswith("In"):
                membership = ("m", 0, depth - variable(1))
                p = ("i", membership, p) if op == "EveryIn" else conj(membership, p)
            return ("a", p) if op.startswith("Every") else neg(("a", neg(p)))
        parts = [emit(arg, bindings, depth) for arg in args]
        if op == "Not":
            return neg(*parts)
        p, q = parts
        if op == "And":
            return conj(p, q)
        if op == "Or":
            return ("i", neg(p), q)
        if op == "Implies":
            return ("i", p, q)
        if op == "Iff":
            return conj(("i", p, q), ("i", q, p))
        raise ValueError(op)

    init_env = {nm: i for i, nm in enumerate(root_vars)}
    return emit(definitions[root_name][1], init_env, len(root_vars))


def canonical(t):
    op, *args = t
    if op == "m":
        return f"m{args[0]},{args[1]};"
    return op + "".join(canonical(a) for a in args)


def encode_formula(t):
    @cache
    def numeral(n):
        z = "z" if n == 0 else app("s", numeral(n - 1))
        return ("l", "s", ("l", "z", z))

    op, *args = t
    if op == "m":
        return app("In", *(numeral(n) for n in args))
    return app({"b": "Bt", "a": "Al", "i": "Im"}[op], *(encode_formula(a) for a in args))


def extend(numeric_step, formula):
    count = 0

    def walk(t):
        nonlocal count
        if isinstance(t, str):
            return t
        tag, a, z = t
        if tag == "a" and not isinstance(a, str) and a[:2] == ("l", "ef"):
            assert z[:2] == ("l", "c") and z[2][:2] == ("l", "a")
            ext = z[2][2]
            found = ext[2]
            assert ext[0] == found[0] == "a" and ext[1][:2] == found[1][:2] == ("a", "c")
            assert found[2] == "a"
            count += 1
            return app(a, ("l", "c", ("l", "a", app(ext[1], app(found[1], app("c", formula, "a"))))))
        return (tag, a if tag == "l" else walk(a), walk(z))

    output = walk(numeric_step)
    assert count == 1
    return output


def normalized(conv, bits, opaque):
    @cache
    def freeze(n):
        if n in opaque:
            return opaque[n]
        tag, *children = conv.nodes[n]
        return n if tag == "v" else conv.node(tag, *(freeze(c) for c in children))

    return conv.normal(freeze(conv.read(bits)))


def decode_quoted(nodes, position):
    def unpack(n, binders):
        for _ in range(binders):
            tag, n = nodes[n]
            assert tag == "l"
        arguments = []
        while nodes[n][0] == "a":
            _, n, operand = nodes[n]
            arguments.append(operand)
        tag, which = nodes[n]
        assert tag == "v" and 0 <= which < binders
        return which, arguments[::-1]

    @cache
    def number(n):
        op, args = unpack(n, 2)
        if op == 0:
            assert not args
            return 0
        assert op == len(args) == 1
        return 1 + number(args[0])

    @cache
    def formula(n, depth):
        op, children = unpack(n, 4)
        assert len(children) == [2, 1, 2, 0][op]
        if op == 2:
            indices = tuple(map(number, children))
            assert all(0 <= i < depth for i in indices)
            return ("m", *indices)
        if op == 3:
            return ("b",)
        if op == 1:
            return ("a", formula(children[0], depth + 1))
        return ("i", *(formula(x, depth) for x in children))

    return formula(position, 0)


def eval_fol(t, dom, mem, env=()):
    op = t[0]
    if op == "b":
        return False
    if op == "m":
        return mem(env[t[1]], env[t[2]])
    if op == "a":
        return all(eval_fol(t[1], dom, mem, (x,) + env) for x in dom)
    a, b_ = t[1], t[2]
    if b_ == ("b",) and a[0] == "a" and a[1][0] == "i" and a[1][2] == ("b",):
        return any(eval_fol(a[1][1], dom, mem, (x,) + env) for x in dom)
    if b_ == ("b",) and a[0] == "i" and a[2][0] == "i" and a[2][2] == ("b",):
        return eval_fol(a[1], dom, mem, env) and eval_fol(a[2][1], dom, mem, env)
    return (not eval_fol(a, dom, mem, env)) or eval_fol(b_, dom, mem, env)


def check_finite_models(definitions, sentence):
    s0 = frozenset()
    s1 = frozenset([s0])
    d = frozenset([s0, s1])
    kpair = lambda x, y: frozenset([frozenset([x]), frozenset([x, y])])
    m_id = frozenset([kpair(s0, s0), kpair(s1, s1)])
    m_sw = frozenset([kpair(s0, s1), kpair(s1, s0)])
    m_c0 = frozenset([kpair(s0, s0), kpair(s1, s0)])
    m_c1 = frozenset([kpair(s0, s1), kpair(s1, s1)])
    maps = [m_id, m_sw, m_c0, m_c1]
    u_set = frozenset(maps)
    c_set = frozenset(frozenset(maps[i] for i in range(4) if (mask >> i) & 1) for mask in range(16))
    dom_set = set()

    def tc(x):
        if x in dom_set:
            return
        dom_set.add(x)
        for y in x:
            tc(y)

    tc(d)
    tc(u_set)
    tc(c_set)
    dom = list(dom_set)
    mem = lambda a, b: a in b
    elem_f = compile_schema(definitions, "Elem", ("d", "j"))
    assert eval_fol(elem_f, dom, mem, (m_id, d))
    assert not eval_fol(elem_f, dom, mem, (m_sw, d))
    assert not eval_fol(elem_f, dom, mem, (m_c0, d))
    assert not eval_fol(elem_f, dom, mem, (m_c1, d))

    def build_vn(n):
        cur = [frozenset()]
        for _ in range(n - 1):
            cur = [frozenset(cur[i] for i in range(len(cur)) if (mask >> i) & 1) for mask in range(1 << len(cur))]
        return cur

    v3 = build_vn(3)
    v4 = build_vn(4)
    body = sentence[1][1][1]
    for x in v3:
        has_tr = any(all(all(z in dc for z in y) for y in dc) and x in dc for dc in v3)
        if has_tr:
            assert not eval_fol(body, v3, mem, (x,))
    for o in (s0, s1, d):
        assert not eval_fol(body, v4, mem, (o,))
    cb_pred = compile_schema(definitions, "CB", ("k",))
    for x in v3:
        assert not eval_fol(cb_pred, v3, mem, (x,))
    for o in (s0, s1, d):
        assert not eval_fol(cb_pred, v4, mem, (o,))


def check(reference_blc, optimized_blc):
    if not __debug__:
        raise RuntimeError("Use the ordinary Python interpreter with assertions enabled.")
    assert digest(reference_blc) == REFERENCE_SHA and digest(optimized_blc) == OPTIMIZED_SHA
    worker = (PACKET / "source/worker.lam").read_bytes()
    assert sha256(worker).hexdigest() == WORKER_SHA
    defs = {k: base.named(v) for k, v in (s.split(" = ", 1) for s in worker.decode().splitlines() if s)}
    schema_defs = load_schema()
    expected = compile_schema(schema_defs, "limit_hlcb")
    word = canonical(expected)
    assert digest(word) == FORMULA_SHA and len(word) == 9541
    assert sum(word.count(c) for c in "bmai") == 5073
    assert (HERE / "axiom.ast").read_text().strip() == word
    check_finite_models(schema_defs, expected)

    defs["D"] = extend(defs["D"], encode_formula(expected))
    numeric = app(defs["count661"], "D", defs["zero"])
    for var in reversed(("Y", "eq", "gN", "g2", "e2", "D")):
        numeric = app(("l", var, numeric), defs[var])

    conv = base.Conversion(eta=False)
    y, count = [base.debruijn(defs[name]) for name in ("Y", "count661")]
    opaque = {conv.read(base.encode(t)): conv.node("v", -1 - i) for i, t in enumerate((y, count))}
    correct = normalized(conv, base.encode(base.debruijn(numeric)), opaque)
    observer = base.debruijn(base.named("(lam w (lam n (n w (lam x x))))"))
    for bits in (reference_blc, optimized_blc):
        t = base.decode(bits)
        assert base.encode(t) == bits
        assert t[0] == "a" and t[1][0] == "l" and t[2] == y
        assert t[1][1][:2] == ("a", app(("v", 0), observer))
        whole = app(("l", t[1][1][2]), t[2])
        root = normalized(conv, base.encode(whole), opaque)
        assert root == correct
        node = root
        for index in FORMULA_PATH:
            node = conv.nodes[node][1 + index]
        recovered = decode_quoted(conv.nodes, node)
        assert recovered == expected
    return {
        "formula_nodes": 5073,
        "formula_sha256": FORMULA_SHA,
        "canonical_bytes": len(word),
        "numerical_conversion": "beta only, Y and count661 opaque",
    }


if __name__ == "__main__":
    args = [(PACKET / "source" / name).read_text().strip() for name in ("reference.blc", "optimized.blc")]
    print(json.dumps(check(*args), sort_keys=True))
