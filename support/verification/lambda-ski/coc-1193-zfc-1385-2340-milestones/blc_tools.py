# maxilism | CC BY 4.0
"""Self-contained Tromp BLC parser, encoder, pinned-AIT compiler, NbE normalizer, and pure-beta checker."""
import hashlib
import re
import sys

sys.setrecursionlimit(100000)


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("ascii")).hexdigest()


def parse_bits(bits: str, depth: int = 0):
    if not bits or not set(bits) <= {"0", "1"}:
        raise ValueError("Expected bare ASCII bits")
    pos = 0
    n = len(bits)

    def read(scope: int):
        nonlocal pos
        if pos >= n:
            raise ValueError("Truncated term")
        if bits[pos] == "1":
            stop = bits.index("0", pos)
            idx = stop - pos - 1
            pos = stop + 1
            if idx >= scope:
                raise ValueError(f"Free de Bruijn variable {idx} at scope {scope}")
            return ("v", idx)
        tag = bits[pos:pos + 2]
        pos += 2
        if tag == "00":
            return ("l", read(scope + 1))
        if tag == "01":
            return ("a", read(scope), read(scope))
        raise ValueError(f"Invalid tag at {pos - 2}")

    term = read(depth)
    if pos != n:
        raise ValueError(f"Trailing bits: {n - pos}")
    return term


def encode(term) -> str:
    out = []

    def go(t):
        tag = t[0]
        if tag == "v":
            out.append("1" * (t[1] + 1) + "0")
        elif tag == "l":
            out.append("00")
            go(t[1])
        elif tag == "a":
            out.append("01")
            go(t[1])
            go(t[2])
        else:
            raise ValueError(f"Cannot encode {tag}")

    go(term)
    return "".join(out)


def bit_len(term) -> int:
    tag = term[0]
    if tag == "v":
        return term[1] + 2
    if tag == "l":
        return 2 + bit_len(term[1])
    if tag == "a":
        return 2 + bit_len(term[1]) + bit_len(term[2])
    raise ValueError(tag)


def sz(term) -> int:
    tag = term[0]
    if tag == "v":
        return 1
    if tag == "l":
        return 1 + sz(term[1])
    if tag == "a":
        return 1 + sz(term[1]) + sz(term[2])
    raise ValueError(tag)


def is_closed(term, depth: int = 0) -> bool:
    tag = term[0]
    if tag == "v":
        return 0 <= term[1] < depth
    if tag == "l":
        return is_closed(term[1], depth + 1)
    if tag == "a":
        return is_closed(term[1], depth) and is_closed(term[2], depth)
    return False


def app(fn, *args):
    for a in args:
        fn = ("a", fn, a)
    return fn


def church(n: int):
    body = ("v", 0)
    for _ in range(n):
        body = ("a", ("v", 1), body)
    return ("l", ("l", body))


def decode_church(term) -> int:
    if not (term[0] == "l" and term[1][0] == "l"):
        raise ValueError(f"Not Church numeral: {term}")
    cur = term[1][1]
    k = 0
    while cur[0] == "a":
        if cur[1] != ("v", 1):
            raise ValueError(f"Bad Church body: {cur}")
        cur = cur[2]
        k += 1
    if cur != ("v", 0):
        raise ValueError(f"Bad Church tail: {cur}")
    return k


def decode_scott(term) -> int:
    k = 0
    while True:
        if not (term[0] == "l" and term[1][0] == "l"):
            raise ValueError(f"Not Scott numeral: {term}")
        body = term[1][1]
        if body == ("v", 0):
            return k
        if not (body[0] == "a" and body[1] == ("v", 1)):
            raise ValueError(f"Bad Scott body: {body}")
        term = body[2]
        k += 1


def named(text: str):
    """Parse Tromp-style named lambda syntax: \\x y. e, let x = e1 in e2, e1 e2, (e), -- comment."""
    lexer = re.compile(r"--[^\n]*|[\\().=]|[a-zA-Z_][a-zA-Z_0-9']*|\s+")
    tokens = []
    pos = 0
    while pos < len(text):
        m = lexer.match(text, pos)
        if m is None:
            raise ValueError(f"Invalid character at offset {pos}: {text[pos:pos+20]!r}")
        w = m[0]
        if not w.isspace() and not w.startswith("--"):
            tokens.append(w)
        pos = m.end()
    i = 0

    def peek():
        return tokens[i] if i < len(tokens) else None

    def take(expected=None):
        nonlocal i
        tok = peek()
        if tok is None or (expected is not None and tok != expected):
            raise ValueError(f"Expected {expected}, found {tok} near {tokens[max(0, i-3):i+3]}")
        i += 1
        return tok

    def ident():
        tok = take()
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9']*", tok) or tok in ("let", "in"):
            raise ValueError(f"Expected identifier, found {tok}")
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
            names = [ident()]
            while peek() != ".":
                names.append(ident())
            take(".")
            body = expr()
            for nm in reversed(names):
                body = ("l", nm, body)
            return body
        if peek() == "let":
            take("let")
            nm = ident()
            take("=")
            val = expr()
            take("in")
            return ("a", ("l", nm, expr()), val)
        t = atom()
        while peek() not in (None, ")", "in"):
            if peek() in ("\\", "let"):
                return ("a", t, expr())
            t = ("a", t, atom())
        return t

    res = expr()
    if peek() is not None:
        raise ValueError(f"Trailing token {peek()}")
    return res


def lower(term, env=()):
    if isinstance(term, str):
        if term == "_":
            raise ValueError("Cannot reference anonymous binder '_'")
        if term not in env:
            raise ValueError(f"Unbound variable {term!r}; env={env}")
        return ("v", env.index(term))
    if term[0] == "l":
        return ("l", lower(term[2], (term[1],) + env))
    return ("a", lower(term[1], env), lower(term[2], env))


def compile_lam(text: str):
    db = lower(named(text))
    bits = encode(db)
    if parse_bits(bits) != db:
        raise ValueError("Roundtrip parse_bits(encode(db)) mismatch")
    return db, bits


def compile_pinned_ait(text: str):
    """Strict pinned Tromp AIT single-binder parser (\\x. e or \\x e, never \\x y. e)."""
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
    db = lower(ast)
    return db, encode(db)


def map_vars(term, fn, depth=0):
    tag = term[0]
    if tag == "v":
        return fn(term[1], depth)
    if tag == "l":
        return ("l", map_vars(term[1], fn, depth + 1))
    if tag == "atom":
        return term
    return ("a", map_vars(term[1], fn, depth), map_vars(term[2], fn, depth))


def shift(term, d, cutoff=0):
    return map_vars(term, lambda k, dep: ("v", k + d) if k >= cutoff + dep else ("v", k))


def contract(term):
    """One capture-avoiding pure-beta contraction (eta=False)."""
    if not (term[0] == "a" and term[1][0] == "l"):
        raise ValueError("Expected beta-redex")
    arg = term[2]

    def subst(idx, depth):
        if idx != depth:
            return ("v", idx - int(idx > depth))
        return shift(arg, depth)

    return map_vars(term[1][1], subst)


def normal(term):
    """Full beta-normalization via NbE (lazy call-by-need, reifies under all lambdas)."""
    class Closure:
        __slots__ = ("body", "env")

        def __init__(self, body, env):
            self.body = body
            self.env = env

    class Delay:
        __slots__ = ("term", "env", "val")

        def __init__(self, term, env):
            self.term = term
            self.env = env
            self.val = None

        def force(self):
            if self.val is None:
                self.val = evaluate(self.term, self.env)
            return self.val

    def evaluate(t, env):
        while True:
            tag = t[0]
            if tag == "atom":
                return (t, ())
            if tag == "v":
                v = env[t[1]]
                return v.force() if isinstance(v, Delay) else v
            if tag == "l":
                return Closure(t[1], env)
            fn = evaluate(t[1], env)
            arg = Delay(t[2], env)
            if not isinstance(fn, Closure):
                head, args = fn
                return (head, (*args, arg))
            t = fn.body
            env = (arg, *fn.env)

    def quote(val, depth):
        if isinstance(val, Closure):
            fresh = (depth, ())
            body = evaluate(val.body, (fresh, *val.env))
            return ("l", quote(body, depth + 1))
        head, args = val
        t = ("v", depth - 1 - head) if isinstance(head, int) else head
        for a in args:
            t = ("a", t, quote(a.force(), depth))
        return t

    return quote(evaluate(term, ()), 0)


def replace_subterm(term, old_sub, atom_node):
    if term == old_sub:
        return atom_node
    tag = term[0]
    if tag == "v" or tag == "atom":
        return term
    if tag == "l":
        return ("l", replace_subterm(term[1], old_sub, atom_node))
    return ("a", replace_subterm(term[1], old_sub, atom_node), replace_subterm(term[2], old_sub, atom_node))


def check_beta_equiv_open(t1, t2, opaque_terms) -> bool:
    """Exact pure-beta (eta=False) equivalence check holding opaque closed subterms fixed."""
    a1, a2 = t1, t2
    for i, op in enumerate(opaque_terms):
        atom = ("atom", f"OP{i}")
        a1 = replace_subterm(a1, op, atom)
        a2 = replace_subterm(a2, op, atom)
    return normal(a1) == normal(a2)
