"""Source certificates for two diagonal functions and their SK observers."""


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


def check_source(family, raw, worker):
    m = lam(app(0, 0))
    half = lam(app(1, app(0, 0)))
    curry = lam(app(half, half))
    if family == 'coc':
        shortened = lam(app(m, half))
        forms = {curry: 'Y', shortened: 'Y'}
    else:
        forms = {m: 'm', curry: lam(app('m', half))}
    raw_counts, compact_counts = {}, {}
    raw_form = abstract(raw, forms, raw_counts)
    compact_form = abstract(worker, forms, compact_counts)
    if family == 'coc':
        assert raw_counts == compact_counts == {'Y': 1}
        assert beta_normal(raw_form) == beta_normal(compact_form)
        for n, count in enumerate((0, 1, 7, 97)):
            assert beta_normal(apply(worker, numeral(n), 'f', 'x')) == iterate('f', count, 'x')
    else:
        assert raw_counts == {'m': 1, lam(app('m', half)): 1}
        assert compact_counts == {'m': 2}
        assert beta_normal(apply(raw_form, 'n', 'f', 'x')) == beta_normal(
            apply(compact_form, 'n', 'f', 'x')
        )


def derive_tape(family, driver, program, named):
    m = lam(app(0, 0))
    seed = numeral(2)
    worker = parse_bits(program['worker'], variables_start_at_zero=family == 'coc')
    check_source(family, read_named(named), worker)
    body = parse_bits(program[driver])
    held_worker = replace(worker, m, 'M')
    assert held_worker != worker and replace(held_worker, 'M', m) == worker
    fragments = program['sk']
    alphabet = {'M': ('S', 'K'), 'D': ('S', 'K', 'M')}
    if driver == 'sixteen':
        alphabet[driver] = ('S', 'K', 'D')
        schedule = iterate('D', 16, seed)
        held = replace(body, worker, 'D')
        assert held != body and replace(held, 'D', worker) == body
        assert beta_normal(held) == schedule
    else:
        alphabet.update(C2=('S', 'K'), F=('S', 'K', 'M'))
        alphabet[driver] = ('S', 'K', 'C2', 'F', 'D')
        f_open = lam(apply(0, 'M', 0))
        f = replace(f_open, 'M', m)
        (clock, actual_worker), actual_seed = body
        assert actual_worker == worker and actual_seed == seed
        held = replace(clock, f, 'F')
        assert held != clock and replace(held, 'F', f) == clock
        schedule = apply(iterate('F', 4, seed), 'D', seed)
        assert beta_normal(apply(held, 'D', seed)) == schedule
        assert beta_normal(apply(f, seed)) == numeral(256)
    sk = {key: tree(fragments[key], letters) for key, letters in alphabet.items()}
    assert beta_normal(denote(sk['M'])) == beta_normal(m)
    assert beta_normal(denote(sk['D'])) == beta_normal(held_worker)
    compiled = sk[driver]
    expression = denote(compiled)
    if driver == 'boosted':
        assert beta_normal(denote(sk['C2'])) == seed
        assert beta_normal(denote(sk['F'])) == beta_normal(f_open)
        expression = replace(expression, 'C2', seed)
        compiled = replace(replace(compiled, 'F', sk['F']), 'C2', sk['C2'])
    assert beta_normal(expression) == schedule
    return receiver_input(replace(replace(compiled, 'D', sk['D']), 'M', sk['M']))


def check_recursion_equation(named):
    """Unfold the actual HG self-application once, leaving its recursive call inert."""
    psi = read_named(named)[1]
    assert isinstance(psi, tuple) and len(psi) == 1

    def substitute(term, argument, depth=0):
        if type(term) is int:
            return argument if term == depth else term - (term > depth)
        if isinstance(term, str):
            return term
        if len(term) == 1:
            return lam(substitute(term[0], argument, depth + 1))
        return app(*(substitute(x, argument, depth) for x in term))

    def call(fn, value):
        (body,) = fn
        return substitute(body, value)

    m, body = call(call(psi, 'H'), 'G')
    assert m == lam(app(0, 0))
    recursive = call(m, body)
    assert recursive == app(body, body)
    counts = {}
    unfolding = abstract(call(call(body, body), 'Y'), {recursive: 'R'}, counts)
    identity = lam(0)
    zero = lam(lam(0))
    shifted = lam(apply('Y', lam(apply(0, 1, 2)), identity, zero))
    expected = apply('Y', lam('G'), lam(app('H', lam(app('R', shifted)))), 'G')
    assert counts == {'R': 1} and beta_normal(unfolding) == beta_normal(expected)
    step = lam(app('f', app(0, identity)))
    value, expected = zero, 'w'
    for _ in range(9):
        assert beta_normal(apply(psi, step, 'w', lam(value))) == expected
        value = lam(lam(app(1, value)))
        expected = app('f', expected)
