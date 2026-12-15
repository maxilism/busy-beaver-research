# maxilism | CC BY 4.0
"""Check the finite premises of the 1RB induction on one common execution.

The proof supplies the counter semantics, pulse descent, separation of
different epochs and induction on the number of completed phases. This
module checks the input, turns, matrix, residues and size inequalities
used there. Every check runs on the actual unrolled symbolic operations.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm
from pathlib import Path

import induct as I
import pulse as D
import replay as R

if not __debug__:
    raise RuntimeError("Run the verifier with assertions enabled")

P = I.P
S = (0, -24, -10, -40, 25)
DIGITS = 23
FIRST_CHANGE = 9048
original_capture = I.capture
original_growth = I.growth
original_mod = I.Lin.__mod__
original_divmod = I.Lin.__divmod__


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def vals(z):
    return tuple(D.val(z, p) for p in (2, 3, 5))


def vmin(xs):
    return tuple(min(row) for row in zip(*(vals(x) for x in xs)))


def raw(k):
    return P.fast.make(P.Q, {k: P.B})


def total(x):
    return F(sum(P.dc(x).values()), P.B)


def check_capture():
    """Cross-check the finite shift against independent modular powers."""
    global alpha, scaled_alpha, scale, delta
    data = original_capture()
    assert data["lam"] == D.lam and vals(D.lam) == (-76, 5, -36)
    alpha = data["alpha"]
    assert dot(S, alpha) == 1
    scale = lcm(*(v.denominator for v in alpha))
    scaled_alpha = tuple(int(scale*v) for v in alpha)
    t = F(data["dx"][1]) / alpha[1]
    assert all(t*v == dx for v, dx in zip(alpha[1:], data["dx"][1:], strict=True))
    assert vals(t)[0] >= 512 and vals(t)[1] >= 120 and D.val(t) == 17
    delta = t / D.lam
    assert D.val(delta) == 53
    packet = D.packet(DIGITS)
    unit = packet["unit"]
    assert D.rem(t/5**17, 5**DIGITS) == unit == 11248909062484117
    print("Pulse depths", packet["depth"], packet["depth"]+1, "unit mod 5^23", unit)
    print("Previous and current scalar shifts have valuations", vals(delta), vals(t))
    return data


def check_source(plans, src):
    """Round-trip every operation, repetition parameter, join and block."""
    start = src.index("Definition pass000")
    stop = src.index("Lemma plans_count")
    src = " ".join(src[start:stop].split()).replace("] ++ [", ";")

    def listing(xs):
        return "[" + ";".join(xs) + "]"

    def signed(x):
        return f"({x})%Z"

    assert len(plans) == 481
    out = []
    for k, (i, seq, rec, glue) in enumerate(plans):
        assert i == k
        clause = "None"
        if rec:
            ds, reg, stop, stride = rec
            clause = f"(Some (Recur {listing(map(signed, ds))} {reg} {signed(stop)} {signed(stride)}))"
        args = listing(f'{op} {signed(n) if op == "shift" else n}' for op, n in glue)
        out.append(f"Definition pass{i:03d} : plan := Plan ({listing(seq)}) {clause} {args}.")
    for i in range(10):
        end = 48*i+48 if i < 9 else len(plans)
        xs = listing(f"pass{j:03d}" for j in range(48*i, end))
        out.append(f"Definition plans{i:02d} : list plan := {xs}.")
    out.append("Definition plans := " + " ++ ".join(f"plans{i:02d}" for i in range(10)) + ".")
    assert " ".join(out) == src


def opening():
    """Apply the G12 plans to the projected common head and vector."""
    global restart
    plans = list(P.r.ev.ops())
    check_source(plans, P.r.ev.source())
    assert P.B == 40 * 2**512 * 3**120 * 5**256
    q, rem = divmod(P.Q, 40)
    assert rem == 0 and 0 <= P.Q < P.B and P.Q-8 >= 512
    assert pow(2, P.Q-8, P.B//40) == q
    assert (P.Q-8-D.center(256)) % (4*5**256) == 0
    state = P.r.ev.fresh(10), False, 3, None, None
    counts = []
    for _, seq, rec, glue in plans:
        n = 1
        if rec:
            ds, reg, stop, stride = rec
            assert stride > 0 and 0 <= reg <= len(counts)
            n, r = divmod(([state[0]] + counts)[reg]-stop, stride)
            assert n >= 2 and r == 0
            counts = [x+n*d for x, d in zip(counts, ds, strict=True)]
        assert all(x >= 0 for x in counts)
        state = P.r.ev.runmany(state, seq, n)
        it = iter(counts)
        counts = []
        for name, arg in glue:
            if name == "make":
                counts.append(arg)
            elif name == "kill":
                assert next(it) == arg
            else:
                assert name == "shift"
                counts.append(next(it)+arg)
        assert next(it, None) is None and all(x >= 0 for x in counts)
        assert state[0] >= 0
    h, z, j, a, b = state
    assert not z and h >= 2 and h % 2 == 0 and j >= 3
    assert all(x >= a for x, a in zip(counts, [20, 31, 21], strict=True))
    assert P.r.ledger.nvar == 243
    word = R.P*13 + R.X*6 + "x" + R.P + "x" + R.P + "p"
    restart = (word, counts.copy(), (h-2, True, j+1, a, b))
    print("G12 opening matched all 481 plans, with 243 exposed powers")
    return state, counts


def checked_divmod(x, m):
    """The prescribed remainder must give an exact affine quotient."""
    q, r = original_divmod(x, m)
    assert m > 0 and 0 <= r < m
    assert P.const(x) == m*P.const(q)+r
    assert P.dc(x) == {k: m*v for k, v in P.dc(q).items()}
    return q, r


def growth(frame, inp, out, v):
    original_growth(frame, inp, out, v)
    assert frame.low == inp[-1]
    assert (frame.stage, v) in [("base", 650), ("ordinary", 833)]
    assert out[-1] > inp[-1]
    for i, y, factor in [(v-4, out[0], 4), (v-1, out[4], 8)]:
        assert frame.producer[i] >= inp[-1]+2 and factor*y >= raw(i)
    if frame.stage == "base":
        # Every inherited column equals A times the corresponding input
        # column, so the previous five coordinates can replace them.
        for y in out:
            row = P.eachrow(y, 5)
            for k in range(1, 468):
                col = (P.dc(x).get(k, 0) for x in frame.first)
                assert P.dc(y).get(k, 0) == dot(row, col)
        print("All 467 inherited columns and both growth edges checked")


class Check(I.Frame):
    """Link counter, sign, remainder and word obligations to the same steps."""

    def attach(self):
        super().attach()
        self.loss = {}
        self.mods = Counter()
        self.producer = {}
        self.pending = None
        self.guards = {}
        self.actions = {}
        self.changed = False
        self.stopped = False
        I.Lin.__mod__ = lambda x, m: self.remainder(x, m)
        I.Lin.__divmod__ = checked_divmod
        P.r.sym.evallog = opening

    def remainder(self, x, m):
        # The active previous-coordinate part of a tested quotient is z*S.
        # GCDs collect exact componentwise minima of all the valuations of z.
        rem = original_mod(x, m)
        assert 0 <= rem < m and 30**6 % m == 0
        self.mods[self.stage] += 1
        d = x.t.d
        assert -1 not in d
        row = tuple(d.get(-i, 0)//m for i in range(1, 6))
        if self.stage in ("ordinary", "exit"):
            assert all(i > 467 or -5 <= i <= -2 for i in d)
            assert all(row[1]*s == S[1]*v for s, v in zip(S, row, strict=True))
        a, b = self.loss.get(self.stage, (0, 0))
        self.loss[self.stage] = gcd(a, *row), gcd(b, dot(row, scaled_alpha))
        return rem

    def one(self, state, fn):
        if fn in ("oz", "ow"):
            self.pending = state[3]
        return super().one(state, fn)

    def batch(self, state, seq, n):
        if n != 1 and "oz" in seq:
            # The penultimate reset group supplies the surviving head.
            # Each pair of ov 2 actions raises the group level once.
            pairs = 0
            visits = []
            for op in seq:
                if op == "ov 2":
                    pairs += 1
                if op == "oz":
                    assert pairs % 2 == 0
                    visits.append(pairs//2)
            assert pairs % 2 == 0 and len(visits) >= 2
            penult = state[2] + (n-1)*(pairs//2) + visits[-2]
            self.pending = (penult, 6)
        return super().batch(state, seq, n)

    def fresh(self, b):
        v = super().fresh(b)
        i = I.top(v)
        assert i == P.r.ledger.nvar
        if i == 1:
            assert b == 10 and self.ep[i] == 0 and self.pending is None
        else:
            j, d = self.pending
            self.pending = None
            assert self.ep[i] > 0 and 4 <= j <= self.high
            assert d in (4, 6) and b == 2*j+d
            self.producer[i] = j
            if self.low is not None:
                assert j >= self.low
        if i == 320:
            # At exposure, this ceiling already covers every earlier producer.
            self.peak = self.high
        return v

    def opening_edges(self, xs):
        sig = dot(S, xs)
        d = P.old(sig)
        assert len(d) == 40 and min(d) == 320 and d[320] == D.d320
        assert vmin(d.values()) == (-56, -1, -26)
        assert vmin(y for x in xs for y in P.old(x).values()) == (-95, -2, -34)
        assert self.producer[320] <= self.peak
        assert all(self.producer[k] > self.peak for k in d if k != 320)
        assert xs[0] > 1000*raw(320)
        assert xs[4] > 1000*raw(320) and xs[4] > self.peak+2

        # Validate every predecessor inequality up to the producer of 320.
        links = [320]
        while I.top(self.src[links[-1]]):
            k = links[-1]
            b = self.src[k]
            prev = I.top(b)
            assert 0 < prev < k and raw(prev) <= 4*b
            assert b <= 2*self.producer[k]+6
            links.append(prev)
        assert len(links) == 39 and links[-2] == 7 and links[-1] == 3
        assert links[1] == 317 and self.producer[3] == 7
        print("Opening chain", *reversed(links))
        print("Other 39 supported origins above the ceiling at exposure 320")

    def boundary(self, xs):
        super().boundary(xs)
        if self.stage == "prefix":
            self.first = xs
            self.opening_edges(xs)
        if self.stage == "restore":
            assert self.origins == {-i: x.c for i, x in enumerate(self.first, 1)}
            sig = dot(S, xs)
            assert len(P.old(sig)) == 55
            assert vmin(P.old(sig).values()) == (-77, -1, -35)
            assert vmin(y for x in xs for y in P.old(x).values()) == (-80, -2, -35)
            # Verify constant and linear parts of the center identity in Q.
            for i, (x, y) in enumerate(zip(self.first, xs, strict=True)):
                row = P.eachrow(y, 5)
                if i > 0:
                    assert row == [alpha[i]*D.lam*u for u in S]
                else:
                    assert row[0] == 1
                assert y.c == x.c - (80 if i == 0 else 0)
                assert dot(row, map(total, self.first)) + sum(P.old(y).values()) == total(x)
                assert dot(row, alpha) == D.lam*alpha[i]
            assert [P.base(x) for x in self.first[1:]] == [
                (3, 0), (-30, 0), (11, F(1, 2)), (6, F(1, 2))
            ]
            print("Exact center, scalar recurrence and 55 new supported terms checked")
        if self.stage == "exit":
            self.entry_p = xs[0]
            for i in range(1, 5):
                assert self.origins[-i-1]-self.first[i].c == delta*alpha[i]
            print("Scalar rollback checked in all active coordinates")

    def hit(self, i, jumps, w, ns, state):
        super().hit(i, jumps, w, ns, state)
        self.at = i
        if self.stage == "prefix" and i == 0:
            assert (w, ns, state) == restart
        if self.stage == "exit" and i <= FIRST_CHANGE:
            assert self.path[-1] == self.ordinary_path[i]

    def guard(self, i, jumps, w, ns, state, seq, n, k, d):
        super().guard(i, jumps, w, ns, state, seq, n, k, d)
        R.guard(i, w, ns, seq, n, d[1:])
        # Compare even the unselected decreasing coordinates at each jump.
        regs = [state[0]] + ns
        residues = tuple((j, value % -u) for j, (value, u) in
                         enumerate(zip(regs, d, strict=True)) if u < 0)
        item = (i, jumps, w, tuple(seq), k, tuple(d))
        if self.stage == "base":
            self.guards[jumps] = item, residues
        if self.stage == "ordinary" or (self.stage == "exit" and i <= FIRST_CHANGE):
            old, previous = self.guards[jumps]
            assert old == item
            if self.stage == "ordinary" or i < FIRST_CHANGE:
                assert previous == residues
            else:
                assert not self.changed and jumps == 99 and k == 0 and d[0] == -20
                assert dict(previous)[0] == 16 and dict(residues)[0] == 12
                assert (state[0]-24) % 20 == 8
                self.changed = True
                print("First changed guard at action", i, "jump", jumps, "h mod 20 from 16 to 12")

    def status(self):
        super().status()
        if self.stage == "restore":
            return
        if self.stage == "ordinary":
            self.ordinary_path = self.path.copy()
        if self.stage in ("ordinary", "exit"):
            a, b = self.loss[self.stage]
            v = vals(F(b, P.B*scale))
            assert v == vals(F(a, P.B))
            assert v == ((-156, 5, -73) if self.stage == "ordinary" else (-141, 5, -76))
            print(self.stage, "minimum valuations of previous scalar coefficient", v)
        else:
            assert self.stage in ("prefix", "base")
        counts = R.stats["direct"], R.stats["jumps"], R.stats["body"]
        expected = {
            "prefix": ((25898, 272, 4216), [3572, 25540]),
            "base": ((25214, 266, 4072), [0, 24849]),
            "ordinary": ((25214, 266, 4072), [0, 24849]),
            "exit": ((23228, 241, 3634), [0])
        }
        assert (counts, R.events) == expected[self.stage]
        print(self.stage, "residues", self.mods[self.stage], "turns, loops and body turns", counts,
              "E0 offsets", R.events)
        if self.stage == "exit":
            assert self.changed and self.stopped
        R.stats.clear()
        R.events.clear()


class CheckedTap(I.Tap):
    def step(self, w, ns, state, pad):
        result, y = super().step(w, ns, state, pad)
        f = self.f
        if result == "halt":
            assert y == "H1"
            assert f.stage == "exit" and f.at == 23521 and state[0] > 0 and not state[1]
            assert w == "p1011101x110101010101010p" and len(ns) == 3 and ns[1] >= 1
            assert I.top(state[0]) == 812 and f.producer[812] >= f.low-1
            assert 2*state[0] > raw(812)
            assert ns[0] >= f.entry_p-29 and state[0] > 3*f.entry_p+1
            if not f.stopped:
                print("H1 at action 23521 with A >= p_N - 29 and h > 3 p_N + 1")
            f.stopped = True
        else:
            assert result == "ok"
            ww, xx, _, op = y
            if f.stage == "ordinary":
                f.actions[f.at] = op
            if f.stage == "exit" and f.at < FIRST_CHANGE:
                assert op == f.actions[f.at]
            if op == "ow":
                assert state[0] == 0 and state[3] and state[4]
                assert w+R.W == ww and ns == xx
            else:
                assert state[0] > 0 and R.turn(f.at, w, ns, op) == (ww, xx)
        return result, y


def run(route_path):
    """Run once in a fresh Python interpreter with the pinned G12 source."""
    P.configure(Path(route_path))
    print(R.table, "A")
    R.local_checks()
    D.finite_control()
    I.Frame = Check
    I.Tap = CheckedTap
    I.growth = growth
    I.capture = check_capture
    I.kernel()
    print("Joined finite checks passed")
