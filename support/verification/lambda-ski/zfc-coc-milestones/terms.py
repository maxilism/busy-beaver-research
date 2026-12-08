"""Closed Tromp BLC, named source syntax and capture-avoiding beta contraction."""

import re


def parse_bits(bits, depth=0):
    if not bits or not set(bits) <= {"0", "1"}:
        raise ValueError("Expected bare ASCII bits")
    pos = 0

    def read(scope):
        nonlocal pos
        if bits[pos:pos + 1] == "1":
            stop = bits.index("0", pos)
            index = stop - pos - 1
            pos = stop + 1
            if index >= scope:
                raise ValueError("Free de Bruijn variable")
            return ("v", index)
        tag = bits[pos:pos + 2]
        pos += 2
        if tag == "00":
            return ("l", read(scope + 1))
        if tag == "01":
            return ("a", read(scope), read(scope))
        raise ValueError("Truncated term")

    term = read(depth)
    if pos != len(bits):
        raise ValueError("Trailing bits")
    return term


def encode(term):
    if term[0] == "v":
        return "1" * (term[1] + 1) + "0"
    if term[0] == "l":
        return "00" + encode(term[1])
    assert term[0] == "a"
    return "01" + encode(term[1]) + encode(term[2])


def named(text):
    """Parse lambda, let, application, parentheses and line comments."""
    lexer = re.compile(r"--[^\n]*|[\\().=]|[a-zA-Z_][a-zA-Z_0-9']*|\s+")
    tokens = []
    pos = 0
    while pos < len(text):
        token = lexer.match(text, pos)
        if token is None:
            raise ValueError(f"Invalid character at offset {pos}")
        word = token[0]
        if not word.isspace() and not word.startswith("--"):
            tokens.append(word)
        pos = token.end()
    i = 0

    def peek():
        return tokens[i] if i < len(tokens) else None

    def take(expected=None):
        nonlocal i
        token = peek()
        if token is None or (expected is not None and token != expected):
            raise ValueError(f"Expected {expected}, found {token}")
        i += 1
        return token

    def identifier():
        token = take()
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9']*", token) or token in ("let", "in"):
            raise ValueError(f"Expected identifier, found {token}")
        return token

    def atom():
        if peek() == "(":
            take("(")
            result = expr()
            take(")")
            return result
        return identifier()

    def expr():
        if peek() == "\\":
            take("\\")
            names = [identifier()]
            while peek() != ".":
                names.append(identifier())
            take(".")
            term = expr()
            for name in reversed(names):
                term = ("l", name, term)
            return term
        if peek() == "let":
            take("let")
            name = identifier()
            take("=")
            value = expr()
            take("in")
            return ("a", ("l", name, expr()), value)
        term = atom()
        while peek() not in (None, ")", "in"):
            if peek() in ("\\", "let"):
                return ("a", term, expr())
            term = ("a", term, atom())
        return term

    result = expr()
    if peek() is not None:
        raise ValueError(f"Trailing token {peek()}")
    return result


def lower(term, env=()):
    if isinstance(term, str):
        if term == "_":
            raise ValueError("Cannot refer to an anonymous binder")
        return ("v", env.index(term))
    if term[0] == "l":
        return ("l", lower(term[2], (term[1],) + env))
    return ("a", lower(term[1], env), lower(term[2], env))


def sexpr(text):
    """Convert the prefix syntax used for the published ZF-4 worker."""
    tokens = iter(re.findall(r"[()]|[^\s()]+", text))

    def read(token):
        if token != "(":
            assert token != ")"
            return token
        first = next(tokens)
        if first == "lam":
            result = ("l", next(tokens), read(next(tokens)))
            assert next(tokens) == ")"
            return result
        result = read(first)
        for token in tokens:
            if token == ")":
                return result
            result = ("a", result, read(token))
        raise ValueError("Unclosed application")

    result = read(next(tokens))
    assert next(tokens, None) is None
    return result


def map_variables(term, action, depth=0):
    if term[0] == "v":
        return action(term[1], depth)
    if term[0] == "l":
        return ("l", map_variables(term[1], action, depth + 1))
    if term[0] == "atom":
        return term
    return ("a", map_variables(term[1], action, depth), map_variables(term[2], action, depth))


def contract(term):
    assert term[0] == "a" and term[1][0] == "l"

    def subst(index, depth):
        if index != depth:
            return ("v", index - int(index > depth))
        return map_variables(term[2], lambda k, d: ("v", k + depth if k >= d else k))

    return map_variables(term[1][1], subst)


def rewrite(term, path, fn, depth=0):
    if not path:
        return fn(term, depth)
    child = int(path[0])
    assert (term[0] == "l" and child == 1) or (term[0] == "a" and child in (1, 2))
    part = rewrite(term[child], path[1:], fn, depth + int(term[0] == "l"))
    return (*term[:child], part, *term[child + 1:])


def occurrences(term, pattern):
    if term[0] == "v":
        return int(term == pattern)
    return int(term == pattern) + sum(occurrences(sub, pattern) for sub in term[1:])


def replace(term, mapping):
    if term in mapping:
        return mapping[term]
    if term[0] in ("v", "atom"):
        return term
    return (term[0], *(replace(part, mapping) for part in term[1:]))


def normal(term):
    """Normalize by evaluation, including every lambda body when reifying."""
    class Closure:
        def __init__(self, body, env):
            self.body, self.env = body, env

    class Delay:
        def __init__(self, term, env):
            self.term, self.env, self.value = term, env, None

        def force(self):
            if self.value is None:
                self.value = evaluate(self.term, self.env)
            return self.value

    def evaluate(term, env):
        while True:
            if term[0] == "atom":
                return (term, ())
            if term[0] == "v":
                value = env[term[1]]
                return value.force() if isinstance(value, Delay) else value
            if term[0] == "l":
                return Closure(term[1], env)
            fn = evaluate(term[1], env)
            arg = Delay(term[2], env)
            if not isinstance(fn, Closure):
                head, args = fn
                return (head, (*args, arg))
            term, env = fn.body, (arg, *fn.env)

    def quote(value, depth):
        if isinstance(value, Closure):
            fresh = (depth, ())
            body = evaluate(value.body, (fresh, *value.env))
            return ("l", quote(body, depth + 1))
        head, arguments = value
        term = ("v", depth - 1 - head) if isinstance(head, int) else head
        for arg in arguments:
            term = ("a", term, quote(arg.force(), depth))
        return term

    return quote(evaluate(term, ()), 0)
