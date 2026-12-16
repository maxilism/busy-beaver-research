# maxilism | CC BY 4.0
"""Five-adic unit from two consecutive pulse defects at finite depths.

The pulse and descent lemmas supply the first input class and prove
that the linear update of the normalized unit persists to all greater
depths. The computation here evaluates its coefficient and powers.
"""
from fractions import Fraction as F

d320 = F(959788023847956968254601260851, 2**56 * 5**26)
lam = F(-41579740005877786780611644851546338719043, 2**76 * 5**36)


def val(x, p=5):
    """Valuation with a sentinel for zero above all finite checks."""
    if not x:
        return 10**8
    if isinstance(x, F):
        return val(x.numerator, p) - val(x.denominator, p)
    n = 0
    while x % p == 0:
        n += 1
        x //= p
    return n


def rem(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def pulse(y, m):
    assert m % 4 == 0
    return (40 * pow(2, y, m) - 8) % m


def center(digits):
    m = 4 * 5**digits
    c = 0
    for _ in range((digits+1)//2 + 1):
        c = pulse(c, m)
    assert c == pulse(c, m)
    return c


def packet(digits, test_depth=None):
    # Two consecutive normalized values, with enough digits left after division.
    t = digits // 2 + 2
    assert 2*t >= digits
    precision = digits + 2*t + 1
    modulus = 4 * 5**precision
    c = center(precision)
    y = c + 2
    seed = (pulse(y, modulus) - c) % modulus
    assert val(seed) == 1
    m = 5**digits
    q = pow(2, c, m)
    assert seed // 5 % m == 24*q % m
    values = []
    for j in range(1, t+2):
        y = pulse(y, modulus)
        defect = (y-c) % modulus
        assert val(defect) == 2*j - 1
        if j >= t:
            values.append(defect // 5**(2*j-1) % m)
    left, right = values
    slope = rem(F(right, left), m)
    assert slope % 5 == 1
    numerator = pow(16, 5**digits, 5**(2*digits+1)) - 1
    assert val(numerator) == digits + 1
    assert 2*q * (numerator // 5**(digits+1)) % m == slope

    # Use only residue representatives of the depth K and pass number N.
    # The slope is 1 modulo 5, so its exponent needs no class modulo 4.
    r = (c-2) % m
    if test_depth is not None:
        assert test_depth % 144 == 6
        r = test_depth % m
    nmod = rem(F(r-42, 36), m)
    n = next(x for x in range(nmod, 4*m, m) if x % 4 == 3)
    k = 36*n + 42
    assert k % 144 == 6 and k % m == r
    last = rem(F(r, 2), m) + 1
    pulse_unit = right * pow(slope, last-(t+1), m) % m
    assert val(lam) == -36 and val(d320) == -26
    u, v = rem(lam * 5**36, m), rem(d320 * 5**26, m)
    unit = pulse_unit * v * pow(u, n, m) % m
    return dict(unit=unit, depth=t)


def finite_control():
    """Check the unit on an exact small exponent, then shift the phase index."""
    digits, k, n = 23, 150, 3
    modulus = 4 * 5**(digits+k+1)
    c = center(digits+k+1)
    y = c + 2
    for _ in range(k//2 + 1):
        y = pulse(y, modulus)
    defect = (y-c) % modulus
    assert val(defect) == k+1
    full = lam**n * d320 * defect
    early = full / lam
    assert val(full) == 17 and val(early) == 53
    assert rem(full / 5**17, 5**digits) == packet(digits, test_depth=k)["unit"]
    assert rem(full / 5**17, 5) == 2 and rem(early / 5**53, 5) == 1
