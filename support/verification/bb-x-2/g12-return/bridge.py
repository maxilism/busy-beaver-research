# maxilism | CC BY 4.0
"""Construct an integer lift of the first exceptional scalar residue.

The checker verifies the proposed eigenvector and multiplier against the
affine map extracted from the ordinary phase. It independently recomputes
the unit using consecutive finite pulse defects.
"""
from fractions import Fraction as F
from math import lcm

import phase as P

alpha = [
    F(-19166348175200292839113051618103582760155928484708381195311,
      296027474588180792651246609502540960491813795267705616717493),
    F(-384092920831, 28000482591704),
    F(3625793707395, 28000482591704),
    F(-298629529368, 3500060323963),
    F(-810425196641, 14000241295852)
]
lam = F(-41579740005877786780611644851546338719043, 2**76 * 5**36)
d320 = F(959788023847956968254601260851, 2**56 * 5**26)


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def nextunit(u, d, m, q):
    """Take one normalized step at defect valuation 2u-1."""
    e = 5**(2*u-1)
    exponent = 4 * (d*pow(4, -1, m) % m) * e
    w = pow(2, exponent, e*5*m) - 1
    assert w % (5*e) == 0
    return 8*q*(w//(5*e)) % m


def pulseunit(q, K, digits):
    m = 5**digits
    d = 24*q % m
    for u in range(1, digits+1):
        d = nextunit(u, d, m, q)
    u = digits+1
    slope = nextunit(u, 1, m, q)
    assert slope == nextunit(u+1, 1, m, q)
    assert nextunit(u, d, m, q) == slope*d % m
    assert d % 5 == 4 and slope % 5 == 1
    return d * pow(slope, K//2+1-u, m) % m


def capture():
    # K is a finite representative. The scalar unit needs n modulo 4*5^23.
    digits = 23
    q = P.Q//40
    m = 5**digits
    K = 6 + 144 * ((40*q-16)*pow(144, -1, m) % m)
    n, r = divmod(K-42, 36)
    assert r == 0 and n % 4 == 3
    unit = pulseunit(q, K, digits) * pow(mod(lam*5**36, m), n, m)
    unit = unit * mod(d320*5**26, m) % m
    assert unit % 5
    # Choose a common multiple giving integer coordinates and preserving
    # the 2- and 3-adic center. We add no extra drift in the inert coordinate.
    ar = [x*5**17 for x in alpha]
    den = lcm(*(x.denominator for x in ar))
    basis = den * (P.B//5**257)
    shift = basis * (pow(basis, -1, m)*unit % m)
    dx = [x*shift for x in ar]
    assert all(x.denominator == 1 for x in dx)
    return dict(alpha=alpha, lam=lam, dx=list(map(int, dx)))
