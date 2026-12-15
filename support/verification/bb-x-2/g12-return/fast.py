# maxilism | CC BY 4.0
"""Sparse affine forms for the 1RB return.

Positive indices represent (raw power - Q)/B. Negative indices carry
derivatives with respect to the five entry coordinates. Frame.attach
installs all sign operations before the first comparison.
"""
from math import gcd

if not __debug__:
    raise RuntimeError("Run the checker without Python optimization.")

modulus = 2**512 * 3**120 * 5**256
q = 1
for _ in range(260):
    q = pow(2, 40*q - 8, modulus)
assert q == pow(2, 40*q - 8, modulus)
B, Q = 40*modulus, 40*q


class Terms:
    """Shared by all translates of the same variable part."""

    __slots__ = 'd', 'top', 'sign', 'div'

    def __init__(self, d):
        self.d = d
        self.top = max(d)
        self.sign = 1 if d[self.top] > 0 else -1
        self.div = None

    def divisible(self, n):
        if self.div is None:
            self.div = gcd(*self.d.values())
        return self.div % n == 0


def make(c, d):
    return Lin(c, Terms(d)) if d else c


class Lin:
    __slots__ = 'c', 't'

    def __init__(self, c, t):
        self.c = c
        self.t = t

    def combine(self, other, k):
        c = self.c + k*other.c
        if self.t is other.t and k == -1:
            return c
        d = self.t.d.copy()
        for i, b in other.t.d.items():
            u = d.get(i, 0) + k*b
            if u:
                d[i] = u
            elif i in d:
                del d[i]
        return make(c, d)

    def __add__(self, other):
        if type(other) is Lin:
            return self.combine(other, 1)
        if not other:
            return self
        return Lin(self.c + other, self.t)

    __radd__ = __add__

    def __sub__(self, other):
        if type(other) is Lin:
            return self.combine(other, -1)
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __neg__(self):
        return self * (-1)

    def __mul__(self, k):
        assert type(k) in (int, bool)
        if not k:
            return 0
        if k == 1:
            return self
        return make(self.c*k, {i: b*k for i, b in self.t.d.items()})

    __rmul__ = __mul__

    def __mod__(self, n):
        assert n > 0 and self.t.divisible(n)
        return self.c % n

    def __divmod__(self, n):
        rem = self % n
        if n == 1:
            return self, rem
        return make(self.c//n, {i: b//n for i, b in self.t.d.items()}), rem

    def __floordiv__(self, n):
        return divmod(self, n)[0]

    def __le__(self, other):
        return not self > other

    def __ge__(self, other):
        return not self < other

    def __index__(self):
        raise AssertionError("A nonconstant affine form cannot be an index.")
