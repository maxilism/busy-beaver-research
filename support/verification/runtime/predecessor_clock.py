"""Symbolic total clocks for the two wiki predecessors in wiki45/NOTE.md.
The full blank formulas are specifications over N, not practical evaluations.
Run this file directly for small literal controls. Do not expand the blank calls.
Original code by maxilism. CC BY 4.0 for original work.
"""
from functools import partial


def P(y): return 2 * y + 8
def H(m, y): return y + 2 * m + 6
def E(a, n): return a + n * P(a) + H(n, a)


def thread(levels, fn, x):
    cost = 0
    for level in levels:
        x, c = fn(level, x)
        cost += c
    return x, cost


def repeated(level, n):
    for _ in range(n):
        yield level


def inner(m, x):
    y = x + 1
    local = y + m * P(y) + H(m, y) + 1
    if m == 0:
        return x + 4, local
    a, c = thread(repeated(m - 1, x + 2), inner, 2)
    return a, local + c


def outer(n, m, a):
    if n not in (16, 17):
        raise ValueError(n)
    s, b, e, reset = (5, 3, 15, 25) if n == 16 else (4, 2, 13, 26)
    t, r = divmod(a, 3)
    assert r == s % 3
    if m:
        z, c = thread(repeated(m - 1, a + 1), partial(outer, n), s)
        return z, a + m * P(a) + H(m, a) + reset + c
    z, c = thread(range(t + 1), inner, b)
    y = z + 1
    return z + 2 * (t + 1) + 2, a + H(0, a) + 6 * t + e + c + y + (t + 1) * P(y) + H(t + 1, y) + 2


def blank_spec(n):
    """Exact mathematical recurrence, terminating over unbounded naturals."""
    if n not in (16, 17):
        raise ValueError(n)
    f = partial(outer, n)
    if n == 16:
        g, c = thread([0, 0], f, 5)
        k, r = divmod(g + 4 - 9, 3)
        assert r == 0
        a, v = thread(range(1, k + 1), f, g)
        j, r = divmod(a + 2 * (k + 1) + 2 - 4, 3)
        assert r == 0
        # The second copy of the first two decrements costs c once again.
        return 172 + c + E(g, 1) + 6 * k + 56 + c + v + E(a, k + 1) + 9 * j + 28
    g, c = thread([0] * 5, f, 4)
    k, r = divmod(g + 6 - 7, 3)
    assert r == 0
    a, v = thread(range(1, k + 2), f, 4)
    j, r = divmod(a + 2 * (k + 2) + 2 - 6, 3)
    assert r == 0
    return 135 + c + E(g, 2) + 6 * k + 42 + v + E(a, k + 2) + 3 * j + 8


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    # Independently established in check-wiki45/spot.py by full tape replay.
    assert outer(16, 0, 5) == (44, 768)
    assert outer(17, 0, 4) == (40, 657)
    for x in range(12):
        assert inner(1, x) == (4 * x + 10, 4 * x * x + 29 * x + 55)
    print('Initial decrements (value, moves): J16 (44,768), J17 (40,657). No huge clock expanded.')
