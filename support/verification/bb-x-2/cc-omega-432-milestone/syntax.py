"""Open lambda terms, binary encodings and the SK ground observer."""


def lam(t):
    return (t,)


def app(f, x):
    return (f, x)


def abstract(tree, replacements, counts):
    if tree in replacements:
        key = replacements[tree]
        counts[key] = counts.get(key, 0) + 1
        return key
    if isinstance(tree, tuple):
        return tuple(abstract(t, replacements, counts) for t in tree)
    return tree


def beta_normal(tree):
    # Untyped normalization by evaluation. Neutral spines remain inert when quoted.
    class Closure:
        def __init__(self, t, env):
            self.t, self.env = t, env

    class Neutral:
        def __init__(self, key, args=()):
            self.key, self.args = key, args

    class Delay:
        def __init__(self, t, env):
            self.t, self.env, self.value = t, env, None

        def force(self):
            if self.value is None:
                self.value = ev(self.t, self.env)
            return self.value

    def ev(t, env):
        while True:
            if type(t) is int:
                v = env[t]
                return v.force() if isinstance(v, Delay) else v
            if isinstance(t, str):
                return Neutral(t)
            if len(t) == 1:
                return Closure(t[0], env)
            f = ev(t[0], env)
            x = Delay(t[1], env)
            if isinstance(f, Closure):
                t, env = f.t, (x,) + f.env
            else:
                return Neutral(f.key, f.args + (x,))

    def quote(v, depth):
        if isinstance(v, Closure):
            return lam(quote(ev(v.t, (Neutral(depth),) + v.env), depth + 1))
        x = depth - 1 - v.key if isinstance(v.key, int) else v.key
        for a in v.args:
            x = app(x, quote(a.force(), depth))
        return x

    return quote(ev(tree, ()), 0)


def numeral(n):
    spine = 0
    for _ in range(n):
        spine = app(1, spine)
    return lam(lam(spine))


S = lam(lam(lam(app(app(2, 0), app(1, 0)))))
K = lam(lam(1))


def replace(t, key, value):
    if t == key:
        return value
    if isinstance(t, tuple):
        return tuple(replace(i, key, value) for i in t)
    return t


def tree(raw, allowed):
    if isinstance(raw, str) and raw in allowed:
        return raw
    if isinstance(raw, list) and len(raw) == 2:
        return tuple(tree(a, allowed) for a in raw)
    raise ValueError("invalid proof certificate leaf or shape")


def denote(t):
    if t == "S":
        return S
    if t == "K":
        return K
    if isinstance(t, tuple):
        return tuple(denote(i) for i in t)
    return t


def apply(head, *arguments):
    for argument in arguments:
        head = (head, argument)
    return head


def iterate(function, n, start):
    for _ in range(n):
        start = (function, start)
    return start


def receiver_input(program):
    # Expand the physical SK realization directly into binary Delta trees.
    delta = "leaf"
    k = (delta, delta)
    s = apply(delta, (delta, (k, delta)), delta)
    stack = [apply(program, apply("S", "K", "K"), "H")]
    pieces = []
    while stack:
        node = stack.pop()
        if isinstance(node, tuple):
            pieces.append("1")
            stack.extend(reversed(node))
        elif node == "leaf":
            pieces.append("0")
        else:
            stack.append({"S": s, "K": k, "H": delta}[node])
    word = "".join(pieces).lstrip("1")
    return word, "".join("10" if bit == "0" else "11" for bit in word)


def parse_bits(bits, variables_start_at_zero=False):
    """Parse a complete BLC term and reject dangling indices."""
    pos = 0
    variable = '0' if variables_start_at_zero else '1'

    def node(depth):
        nonlocal pos
        if pos >= len(bits):
            raise ValueError('incomplete BLC')
        if bits[pos] == variable:
            first = pos
            while pos < len(bits) and bits[pos] == variable:
                pos += 1
            index = pos - first - 1
            if pos == len(bits) or index >= depth:
                raise ValueError('invalid or free BLC variable')
            pos += 1
            return index
        pos += 1
        tag = bits[pos]
        pos += 1
        return lam(node(depth + 1)) if tag == '0' else app(node(depth), node(depth))

    if not bits or set(bits) - {'0', '1'}:
        raise ValueError('non-binary BLC')
    result = node(0)
    if pos != len(bits):
        raise ValueError('trailing BLC syntax')
    return result


def read_named(term, context=()):
    """Named terms use ['lambda', 'x y', body] and left-associated arrays."""
    if isinstance(term, str):
        return context.index(term)
    if term[0] == 'lambda':
        names = term[1].split()
        result = read_named(term[2], tuple(reversed(names)) + context)
        for _ in names:
            result = lam(result)
        return result
    return apply(*(read_named(part, context) for part in term))
