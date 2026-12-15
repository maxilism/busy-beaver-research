# maxilism | CC BY 4.0
"""Finite obligations for entry, the ordinary return and the exceptional exit.

The joined driver extends Frame and Tap to verify the physical words and
residue bounds during this same execution.
"""
from collections import Counter
from fractions import Fraction as F
from math import lcm

import bridge
import phase as P
from phase import fast, r, dc, const, lin

Lin = fast.Lin


def capture():
    return bridge.capture()


def top(x):
    return x.t.top if lin(x) else 0


def raw(i):
    return fast.make(P.Q, {i: P.B})


class Tag(tuple):
    """A retained descriptor together with its producing epoch."""

    def __new__(cls, obj, e):
        if obj is None:
            return None
        s = super().__new__(cls, obj)
        s.e = e
        return s


class Frame:
    def __init__(f):
        f.epoch = f.E = 0
        f.d = 3
        f.high = f.floor = 4
        f.lastoz = None
        f.ep = {}
        f.entry = f.cut = 0
        f.origins = {}
        f.low = None
        f.src = {}
        f.clear('prefix')

    def comp(f, x):
        """Check the dominant raw power, then bound every lower term."""
        if not lin(x):
            return (x > 0) - (x < 0)
        t = x.t
        f.s['sign'] += 1
        rec = f.memo.get(t)
        if rec is None:
            i = t.top
            assert i > 0
            e = f.ep[i]
            if f.entry:
                assert i > f.cut and e >= f.entry
            assert all(e > f.ep[k] for k in t.d if k > 0 and k != i)
            # Before the first renewal, negative slots are zero variables.
            # Later slot -j denotes the jth older coordinate minus its
            # reference, scaled by 1/B. The references can be rational.
            corr = sum(v for k, v in t.d.items() if k > 0) * P.Q
            if f.entry:
                corr += sum(f.origins[k]*v for k, v in t.d.items() if k < 0)
                if type(corr) is F and corr.denominator == 1:
                    corr = int(corr)
            rec = f.memo[t] = (corr, sum(map(abs, t.d.values())))
            f.s['forms'] += 1
        corr, norm = rec
        norm += abs(P.B*x.c - corr)
        if type(norm) is not int:
            norm = int(norm) + 1
        f.m['normbits'] = max(f.m['normbits'], norm.bit_length())
        assert norm < P.B*2**80 and norm < 2**1460
        return t.sign

    def fresh(f, b):
        """Record a newly exposed power and its descriptor subtraction."""
        assert f.comp(b) > 0
        y = r.ledger.rated(b)
        i = top(y)
        f.ep[i], f.src[i] = f.E, b
        if f.entry:
            assert f.E >= f.entry
        if f.low is not None:
            assert b >= 2*f.low+4
        return y

    def do(f, k):
        """Record a producing call at level k."""
        assert f.floor <= k
        if f.high > k:
            f.s['dip'] += 1
            assert f.high == k+1 and k >= 4
        if f.high < k:
            f.floor = f.high+1
            f.high = k
            f.epoch += 1
        if f.low is not None:
            assert k >= f.low
        f.d = 3

    def one(f, st, fn):
        h, z, j, a, b = st
        if fn in ('oz', 'ow'):
            f.E = a.e
            f.d -= 1
            assert f.d >= 1
        if fn == 'oz' or fn.startswith('op1'):
            f.do(j - (fn == 'oz'))
        h0 = h
        h, z, j, x, y = r.ev.single(st, fn)
        # A surge uses exactly two positive calls between the two resets.
        if fn == 'oz':
            used = False
            if f.lastoz and f.lastoz[0] == 2 and f.high == st[2]-1:
                _, prev, old, tag = f.lastoz
                if all(k < 0 or f.ep[k] < tag for k in dc(prev)) and top(h0) == top(old):
                    assert old >= 8*(prev+1)
                    if 8*(h0+1) >= 7*old:
                        f.floor = 4
                        f.epoch += 1
                        used = True
                        f.s['surge'] += 1
            f.lastoz = None if used else (0, h0, h+1, f.E)
        elif fn.startswith('op1') and f.lastoz:
            f.lastoz = (f.lastoz[0]+1, *f.lastoz[1:])
        elif fn == 'ow':
            f.lastoz = None
        if fn == 'oz':
            a, b = Tag(x, f.epoch), Tag(y, f.epoch)
        elif fn == 'ow':
            a, b = b, None
        elif fn.startswith('op1'):
            a, b = Tag(x, b.e) if b else None, Tag(y, f.epoch)
        return h, z, j, a, b

    def batch(f, st, seq, n):
        """Use monotone call levels and the last two producing visits."""
        if n == 1:
            return r.ev.applyall(st, seq)
        f.lastoz = None
        h, z, j, a, b = st
        visits = []
        k = 0
        if 'oz' in seq:
            for c in seq:
                if c == 'ov 2':
                    k += 1
                if c == 'oz':
                    visits.append(k//2)
            k //= 2
            assert f.d >= 2 and f.floor <= j+visits[0]
            if f.low is not None:
                assert f.high <= j+visits[0]
            f.do(j+(n-1)*k+visits[-2])
            f.E = f.epoch
            f.do(j+(n-1)*k+visits[-1])
            h, z, j, a, b = r.v.repeat(st, seq, n)
            return h, z, j, Tag(a, f.epoch), Tag(b, f.epoch)
        for c in seq:
            if c.startswith('ov'):
                k += not z
                z = not z
            else:
                visits.append(k)
        h, z, j2, a, b = r.v.repeat(st, seq, n)
        if visits:
            assert f.floor <= j+visits[0]
            if f.low is not None:
                assert f.high <= j+visits[0]
            f.do(a[0])
            a = Tag(a, f.epoch)
            f.do(b[0])
            b = Tag(b, f.epoch)
        return h, z, j2, a, b

    def hit(f, i, jumps, w, ns, state):
        h, z, j = state[:3]
        assert h >= 0 and j >= 3 and all(v >= 0 for v in ns)
        if f.low is not None:
            assert w[0] == 'p' and ns[0] > 124
        small = tuple(n if n <= 15 else None for n in ns)
        f.path.append((i, jumps, w, small, h if h < 8 else 8+h % 2, z))

    def guard(f, i, jumps, w, ns, state, seq, repeat, k, d):
        source = ([state[0]]+ns)[k]
        stride = -d[k]
        val = (i, jumps, w, k, stride, source % stride, seq, d)
        assert jumps == len(f.packet)
        f.packet.append(val)
        if f.low is not None:
            assert d[1] >= 0 and k != 1
        assert repeat >= 2 and source+(repeat+1)*d[k] < 24
        for v, delta in zip([state[0]]+ns, d, strict=True):
            if delta < 0:
                assert v+repeat*delta >= 24
        for v, delta in zip(ns, d[1:], strict=True):
            assert min(v, v+(repeat-1)*delta) >= (24-delta if delta < 0 else 15)

    def attach(f):
        Lin.__lt__ = lambda x, y: f.comp(x-y) < 0
        Lin.__gt__ = lambda x, y: f.comp(x-y) > 0
        Lin.__eq__ = lambda x, y: f.comp(x-y) == 0
        Lin.__bool__ = lambda x: f.comp(x) != 0
        Lin.__abs__ = lambda x: x if f.comp(x) > 0 else -x
        r.ev.op = r.sym.op = f.one
        r.ev.runmany = f.batch
        r.ev.fresh = f.fresh

    def status(f):
        completed = len(f.path) - (f.stage == 'exit')
        print(f.stage, 'completed actions', completed, 'jumps', len(f.packet),
              'epoch', f.epoch, 'powers', r.ledger.nvar, 'signs', f.s['sign'],
              'norm bits', f.m['normbits'], 'dips', f.s['dip'], 'surges', f.s['surge'])

    def boundary(f, xs):
        p, x, h, j, a = xs
        assert f.d == 3 and f.high == a and f.floor == a-2 and f.lastoz is None
        assert max(f.ep.values()) < f.epoch
        assert j >= a+10 and min(xs) > 161
        for x in xs:
            assert f.comp(x) > 0
            corr, norm = f.memo[x.t]
            assert norm + abs(x.c*P.B - corr) < P.B*2**32

    def clear(f, stage):
        f.s, f.m, f.memo = Counter(), Counter(), {}
        f.stage = stage
        f.packet, f.path = [], []


def pack(xs, e):
    p, x, h, j, a = xs
    return [p, x], (h, False, j, Tag((a, 6), e), Tag((a, 4), e))


def growth(f, inp, out, v):
    for x, i, u in [(out[0], v-4, 4), (out[-1], v-1, 8)]:
        assert u*x >= raw(i)
        assert f.src[i] >= 2*(inp[-1]+2)+10
    assert out[0] > inp[0] and out[-1] > inp[-1]


class Tap:
    """The joined driver extends this hook for direct word turns."""

    def __init__(self, t, f):
        self.t, self.f = t, f

    def step(self, w, ns, state, pad):
        return self.t.step(w, ns, state, pad)


def confirm_map(xs, ys, cut):
    """Check that all older coefficients factor through the five entry columns."""
    for y in ys:
        row = P.eachrow(y, 5)
        den = lcm(*(x.denominator for x in row))
        change = P.linearcomb([int(den*x) for x in row], xs)
        older = {k: den*v for k, v in dc(y).items() if 0 < k <= cut}
        assert older == dc(change)


def renewal(xs, clean, out):
    """Check the affine law for free older coordinates and new raw powers."""
    for y, z in zip(clean, out, strict=True):
        row = P.eachrow(y, 5)
        den = lcm(*(x.denominator for x in row))
        ints = [int(den*x) for x in row]
        residual = z*den - P.linearcomb(ints, clean)
        assert dc(residual) == {k+183: v*den for k, v in dc(y).items() if k > 0}
        assert const(residual) == y.c*den - P.linearcomb(ints, map(const, xs))


def kernel():
    data = capture()
    t = P.running()
    f = Frame()
    f.attach()
    ok, start = t.start()
    assert ok == 'ok'
    t = Tap(t, f)
    i, jumps, w, ns, state = P.advance(t, *start, 26226, guard=f.guard, hit=f.hit)
    assert i == 26226 and jumps == 272 and w == 'p1000001101x110'
    xs = P.flatten(ns, state)
    f.boundary(xs)
    assert xs[-1] > raw(320) and xs[0] > 1000*raw(320)
    e0, v0 = f.epoch, r.ledger.nvar
    assert e0 == 1378 and v0 == 467 and state[3].e == e0 == state[4].e
    f.status()

    # Append five independent derivative columns while replaying phase zero.
    f.clear('base')
    marked = [x+fast.make(0, {-i: P.B}) for i, x in enumerate(xs, 1)]
    f.high = f.low = marked[-1]
    f.floor = f.high-2
    result = P.advance(t, w, *pack(marked, e0), 25535, guard=f.guard, hit=f.hit)
    i, jumps, w1, ns, state = result
    assert i == 25535 and jumps == 266 and w == w1
    ys = P.flatten(ns, state)
    assert not f.s['dip'] and f.epoch == e0+387 and f.s['surge'] == 46
    assert state[3].e == state[4].e == f.epoch
    e1, v1 = f.epoch, r.ledger.nvar
    assert v1 == 650
    growth(f, marked, ys, v1)
    confirm_map(xs, ys, v0)
    epochs = f.ep.copy()
    seq = [f.ep[k]-e0 for k in range(v0+1, v1+1)]
    assert min(seq) >= 0
    packet, path = f.packet, f.path
    f.status()

    # Replace the older raw powers by the five free coordinates.
    f.clear('restore')
    f.cut, f.entry = v0, e0
    f.origins = {-i: const(x) for i, x in enumerate(xs, 1)}

    def isolate(x, offset=0):
        return fast.make(x.c+offset, {k: a for k, a in dc(x).items() if k < 0 or k > f.cut})

    clean = list(map(isolate, ys))
    assert f.high == ys[-1] and f.floor == ys[-1]-2 and f.lastoz is None and f.d == 3
    f.high = clean[-1]
    f.floor = f.high-2
    f.boundary(clean)
    f.status()

    for stage in ('ordinary', 'exit'):
        f.clear(stage)
        f.ep = epochs.copy()
        r.ledger.nvar = v1
        f.epoch, f.lastoz, f.d = e1, None, 3
        f.origins = {-i: const(x) for i, x in enumerate(xs, 1)}
        if stage == 'ordinary':
            inp = clean
        else:
            # Move the finite residue representative while keeping the real
            # input unchanged. The rollback equation A rb = dx is exact.
            dx, a = data['dx'], data['alpha']
            transfer = F(dx[1])/a[1]
            assert all(x == y*transfer for x, y in zip(dx, a, strict=True))
            rb = [x*transfer/data['lam'] for x in a]
            assert all(P.linearcomb(P.eachrow(y, 5), rb) == z
                       for y, z in zip(ys, dx, strict=True))
            for j, v in enumerate(rb, 1):
                f.origins[-j] += v
            inp = [isolate(x, d) for x, d in zip(ys, dx, strict=True)]
        f.high = f.low = inp[-1]
        f.floor = f.high-2
        f.boundary(inp)
        n = 25535 if stage == 'ordinary' else 23522
        i, jumps, w2, new, st = P.advance(t, w, *pack(inp, e1), n, guard=f.guard, hit=f.hit)
        if stage == 'ordinary':
            assert w2 == w and i == 25535 and jumps == 266
            assert f.path == path and f.packet == packet
            out = P.flatten(new, st)
            f.boundary(out)
            assert f.epoch == e1+387 and not f.s['dip'] and f.s['surge'] == 46
            assert st[3].e == st[4].e == f.epoch
            assert [f.ep[k]-e1 for k in range(v1+1, r.ledger.nvar+1)] == seq
            growth(f, inp, out, r.ledger.nvar)
            renewal(xs, clean, out)
            print('Ordinary return reproduces the affine map and all 183 epochs.')
        else:
            # advance returns early only on a checked H1 transition.
            assert i == 23521 and i < n and jumps == 241
            assert not f.s['dip'] and f.s['surge'] == 39 and r.ledger.nvar == 812
            assert f.packet[:99] == packet[:99]
            assert packet[99][:2] == f.packet[99][:2] == (9048, 99)
            assert packet[99][3:6] == (0, 20, 16)
            assert f.packet[99][3:6] == (0, 20, 12)
            assert w2 == 'p1011101x110101010101010p' and not st[1]
            assert new[1] > 0 and new[0] >= inp[0]-29
            assert st[0] > 3*inp[0]+1 and 2*st[0] > raw(812)
        f.status()
