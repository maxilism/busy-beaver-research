# maxilism | CC BY 4.0
"""Run one finite template, choosing and checking its affine loop counts."""
from fractions import Fraction as F
from operator import index

import fast
import route2 as r

table = r.table
B, Q = fast.B, fast.Q


def configure(route_path):
    r.ev.configure(route_path)


def running():
    r.ledger.nvar = 0
    r.ev.op = r.ev.single
    r.ev.fresh = r.ledger.rated
    r.ev.runmany = r.v.repeat
    return r.T()


def lin(x):
    return type(x) is fast.Lin


def dc(x):
    return x.t.d if lin(x) else {}


def const(x):
    return x.c if lin(x) else x


def old(x, k=0):
    return {i: F(y, B) for i, y in dc(x).items() if i > k}


def base(x):
    s = sum(old(x).values())
    return F(const(x)) - s*Q, s


def flatten(ns, state):
    h, z, j, a, b = state
    assert not z and a[0] == b[0] and a[1] == 6 and b[1] == 4
    assert len(ns) == 2
    return ns + [h, j, a[0]]


def eachrow(x, dims):
    return [F(dc(x).get(-i, 0), B) for i in range(1, dims+1)]


def linearcomb(row, xs):
    return sum(x*y for x, y in zip(row, xs, strict=True))


def advance(t, w, ns, state, nsteps, guard, hit):
    """Reuse a body only when the physical and scalar checks both succeed."""
    history, stream = {}, []
    jumps = 0
    for i in range(nsteps):
        h, z = state[:2]
        key = (w, z, h % 2)
        rep = history.get(key)
        hit(i, jumps, w, ns, state)
        if rep is not None:
            idx, p, previous = rep
            d = [x-y for x, y in zip(ns, p, strict=True)]
            seq = stream[idx:i]
            dh = h-previous[0] if 'oz' not in seq else 0
            if ('ow' not in seq and r.ledger.supported(seq, h, z)
                    and all(abs(x) < 5000 for x in [dh]+d)):
                dh, d = index(dh), list(map(index, d))
                # Leave a margin of 24 on every declining register.
                choices = [((y-24)//-x, k) for k, (x, y) in
                           enumerate(zip([dh]+d, [h]+ns, strict=True)) if x < 0]
                assert choices
                n, k = min(choices)
                if n > 1:
                    guard(i, jumps, w, ns, state, seq, n, k, [dh]+d)
                    jumps += 1
                    state = r.ev.runmany(state, seq, n)
                    ns = [x+n*y for x, y in zip(ns, d, strict=True)]
                    history.clear()
                    stream.append(None)
                    continue
        history[key] = i, ns, state
        status, out = t.step(w, ns, state, 3)
        if status == 'halt':
            assert out == 'H1'
            return i, jumps, w, ns, state
        assert status == 'ok'
        w, ns, state, fn = out
        stream.append(fn)
    return nsteps, jumps, w, ns, state
