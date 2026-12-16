# maxilism | CC BY 4.0
"""Zero-dependency verifier for coc-1508.lam, coc-1508.blc, and coc-1542.blc."""

import hashlib
import os
import subprocess
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SHA_1508 = "45e706ee6e9935991bee9cbe57fc36a583dbc6b85faa17a008a528c829f32dbf"
SHA_1542 = "83a15679b02e3ac22896ef9b768df754a454fe9ef58b2f041798c2dd345c2dad"

TOKEN_RE = re.compile(r"--[^\n]*|[\\().=]|[A-Za-z_][A-Za-z0-9_']*|\s+")


def parse_lam(text: str):
    """Parse the explicitly dotted, nonrecursive-let subset used by the listing.

    AST nodes: int (0-based de Bruijn index), (body,) for lambda, (f, x) for app.
    `let x = e1 in e2` compiles directly to `((body_with_x,), e1)` with zero beta steps.
    """
    tokens = []
    pos = 0
    for m in TOKEN_RE.finditer(text):
        if m.start() != pos:
            raise ValueError(f"unexpected character at offset {pos}: {text[pos:pos+10]!r}")
        pos = m.end()
        tok = m.group(0)
        if not tok.isspace() and not tok.startswith("--"):
            tokens.append(tok)
    if pos != len(text):
        raise ValueError(f"trailing unexpected input at offset {pos}")

    i = 0

    def peek():
        return tokens[i] if i < len(tokens) else None

    def take(expected=None):
        nonlocal i
        tok = peek()
        if expected is not None and tok != expected:
            raise ValueError(f"expected {expected!r}, got {tok!r} at token {i}")
        i += 1
        return tok

    def identifier():
        name = take()
        if name is None or name in ("let", "in") or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name):
            raise ValueError(f"expected a variable name, got {name!r}")
        return name

    def expr(env):
        tok = peek()
        if tok == "\\":
            take("\\")
            name = identifier()
            take(".")
            return (expr((name,) + env),)
        if tok == "let":
            take("let")
            name = identifier()
            take("=")
            rhs = expr(env)
            take("in")
            body = expr((name,) + env)
            return ((body,), rhs)
        return app_chain(env)

    def app_chain(env):
        head = atom(env)
        while peek() not in (None, ")", "in", ".", "="):
            head = (head, atom(env))
        return head

    def atom(env):
        tok = peek()
        if tok == "(":
            take("(")
            val = expr(env)
            take(")")
            return val
        if tok is None or tok in (")", ".", "=", "in"):
            raise ValueError(f"unexpected token {tok!r} at token {i}")
        name = identifier()
        if name == "_":
            raise ValueError("wildcard '_' cannot be referenced as a variable")
        try:
            return env.index(name)
        except ValueError as exc:
            raise ValueError(f"unbound variable {name!r}") from exc

    ast = expr(())
    if i != len(tokens):
        raise ValueError(f"unexpected trailing token {tokens[i]!r} at token {i}")
    return ast


def encode_blc(term) -> str:
    """Encode a de Bruijn AST into standard 1-based Tromp BLC bits."""
    if type(term) is int:
        return "1" * (term + 1) + "0"
    if len(term) == 1:
        return "00" + encode_blc(term[0])
    return "01" + encode_blc(term[0]) + encode_blc(term[1])


def decode_blc(bits: str):
    """Decode standard 1-based Tromp BLC bits into a closed de Bruijn AST."""
    pos = 0

    def node(depth):
        nonlocal pos
        if pos >= len(bits):
            raise ValueError("truncated BLC stream")
        if bits[pos] == "1":
            start = pos
            while pos < len(bits) and bits[pos] == "1":
                pos += 1
            idx = pos - start - 1
            if pos == len(bits) or idx >= depth:
                raise ValueError("invalid or free BLC variable")
            pos += 1
            return idx
        pos += 1
        tag = bits[pos]
        pos += 1
        return (node(depth + 1),) if tag == "0" else (node(depth), node(depth))

    if not bits or set(bits) - {"0", "1"}:
        raise ValueError("non-binary BLC stream")
    ast = node(0)
    if pos != len(bits):
        raise ValueError("trailing bits in BLC stream")
    return ast


def beta_normal(term):
    """Call-by-need normalization by evaluation supporting free string symbols."""
    class Closure:
        __slots__ = ("t", "env")
        def __init__(self, t, env):
            self.t, self.env = t, env

    class Neutral:
        __slots__ = ("head", "args")
        def __init__(self, head, args=()):
            self.head, self.args = head, args

    class Thunk:
        __slots__ = ("t", "env", "val")
        def __init__(self, t, env):
            self.t, self.env, self.val = t, env, None
        def force(self):
            if self.val is None:
                self.val = ev(self.t, self.env)
            return self.val

    def ev(t, env):
        while True:
            if type(t) is int:
                v = env[t]
                return v.force() if isinstance(v, Thunk) else v
            if isinstance(t, str):
                return Neutral(t)
            if len(t) == 1:
                return Closure(t[0], env)
            fn = ev(t[0], env)
            arg = Thunk(t[1], env)
            if isinstance(fn, Closure):
                t, env = fn.t, (arg,) + fn.env
            else:
                return Neutral(fn.head, fn.args + (arg,))

    def quote(v, depth):
        if isinstance(v, Closure):
            return (quote(ev(v.t, (Neutral(depth),) + v.env), depth + 1),)
        out = depth - 1 - v.head if type(v.head) is int else v.head
        for a in v.args:
            out = (out, quote(a.force(), depth))
        return out

    return quote(ev(term, ()), 0)


def church(n: int):
    body = 0
    for _ in range(n):
        body = (1, body)
    return ((body,),)


def iterate_sym(sym: str, n: int, seed):
    out = seed
    for _ in range(n):
        out = (sym, out)
    return out


def read_blc_file(name: str, expected_len: int, expected_sha: str) -> str:
    bits = (HERE / name).read_text(encoding="ascii").removesuffix("\n")
    assert len(bits) == expected_len, f"{name}: length {len(bits)} != {expected_len}"
    assert set(bits) == {"0", "1"}
    digest = hashlib.sha256(bits.encode("ascii")).hexdigest()
    assert digest == expected_sha, f"{name}: sha256 mismatch {digest}"
    return bits


def main() -> None:
    bits_1508 = read_blc_file("coc-1508.blc", 1508, SHA_1508)
    bits_1542 = read_blc_file("coc-1542.blc", 1542, SHA_1542)

    # 1. Compile coc-1508.lam and verify exact bit-for-bit equality with coc-1508.blc
    ast_1508 = parse_lam((HERE / "coc-1508.lam").read_text(encoding="ascii"))
    compiled_bits = encode_blc(ast_1508)
    assert compiled_bits == bits_1508, (
        f"bit mismatch: compiled {len(compiled_bits)} bits vs {len(bits_1508)} bits"
    )
    assert ast_1508 == decode_blc(bits_1508)
    if compiler := os.environ.get("BLC"):
        output = subprocess.check_output([compiler, "blc", str(HERE / "coc-1508.lam")])
        if output != bits_1508.encode("ascii"):
            raise ValueError("Tromp compiler output differs from coc-1508.blc")
        print("Tromp compiler matched all 1,508 bits.")

    # 2. Verify exact component bit breakdown of coc-1508.lam
    (driver_lam, c2) = ast_1508
    ((((c_0, c_1), c_2), worker), c_3) = driver_lam[0]
    assert (c_0, c_1, c_2, c_3) == (0, 0, 0, 0) and c2 == church(2)
    assert len(encode_blc(worker)) == 1472

    (w_body, y_comb) = worker
    ((((d_var, step_blk), r0), empty_ctx), leaves_cb) = w_body[0][0][0]
    (lam_eq, eq_def) = step_blk
    (lam_v, v_def) = lam_eq[0]
    (lam_vs, vs_def) = lam_v[0]
    (lam_h, h_def) = lam_vs[0]
    derive = lam_h[0]

    part_bits = {
        "driver": 1508 - len(encode_blc(worker)),
        "Y": len(encode_blc(y_comb)),
        "eq": len(encode_blc(eq_def)),
        "V": len(encode_blc(v_def)),
        "vs": len(encode_blc(vs_def)),
        "h": len(encode_blc(h_def)),
        "derive": len(encode_blc(derive)),
        "leaves": len(encode_blc(leaves_cb)),
        "framing": 4 + 4 + 8 + len(encode_blc(d_var)) + len(encode_blc(r0)) + len(encode_blc(empty_ctx)) + 16,
    }
    expected_bits = {
        "driver": 36, "Y": 25, "eq": 238, "V": 37, "vs": 20,
        "h": 342, "derive": 684, "leaves": 77, "framing": 49,
    }
    assert part_bits == expected_bits and sum(part_bits.values()) == 1508

    # 3. Verify outer 16-iteration schedule on coc-1508.blc with worker held inert
    sched_1508 = ((((((0, 0), 0), "delta"), 0),), c2)
    assert beta_normal(sched_1508) == iterate_sym("delta", 16, church(2))

    # 4. Verify coc-1542.blc wraps the identical 1,472-bit worker in the B = g^4(2) clock
    ((clock_1542, worker_1542), seed_1542) = decode_blc(bits_1542)
    assert worker_1542 == worker and seed_1542 == church(2)
    assert len(encode_blc(clock_1542)) == 50
    ((clock_body,), clock_c2) = clock_1542
    ((c_a, c_b), step_f), c_d = clock_body
    assert (c_a, c_b, c_d) == (0, 0, 0) and clock_c2 == church(2)
    assert step_f == (((0, ((0, 0),)), 0),)
    assert beta_normal((((((0, 0), "F"), 0),), clock_c2)) == iterate_sym("F", 4, church(2))
    assert beta_normal((step_f, church(2))) == church(256)

    # 5. Evaluate the actual 1,472-bit worker on stages 0..3 -> 0, 1, 7, 97 (6, 11, 41, 491 bits)
    for stage, expected_leaves in enumerate((0, 1, 7, 97)):
        nf = beta_normal((worker, church(stage)))
        assert nf == church(expected_leaves), f"stage {stage}: unexpected normal form"
        nf_bits = len(encode_blc(nf))
        assert nf_bits == 5 * expected_leaves + 6

    print(
        "PASS: coc-1508.lam compiles bit-for-bit to coc-1508.blc (36 + 1,472 = 1,508 bits), "
        "coc-1542.blc shares the exact 1,472-bit worker (70 + 1,472 = 1,542 bits), "
        "and stages 0..3 yield Church numerals 0, 1, 7, 97 (6, 11, 41, 491 BLC bits)."
    )


if __name__ == "__main__":
    main()
