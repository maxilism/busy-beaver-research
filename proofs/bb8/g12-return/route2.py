# maxilism | CC BY 4.0
"""Generate the reflected word turns of the 1RB machine.

The joined driver checks each direct turn independently. A power token
is crossed using the literal effect on one unit, with no outside reads.
"""
from functools import lru_cache
from operator import index
from types import SimpleNamespace

import fast
import scalar as ev

v = ev
table = '1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ'
rules = {
    q+str(i): row[3*i:3*i+3]
    for q, row in zip('ABCDEFGH', table.split('_'), strict=True)
    for i in range(2)
}
X, Y, Z = '10', '00', '110'
P, W = X+Z, Z*2
units = {'x': X*2, 'p': P, 'y': Y*2}
words = {**units, 'u': '1010', 'v': '01110', 'w': '1111'}


def crossings():
    result = {}
    for state, a, b in (('F','x','u'), ('F','p','v'), ('G','x','w'),
                        ('C','u','x'), ('C','v','p'), ('B','u','x'), ('B','w','y')):
        q = state
        bits = list(words[a])
        direction = 'R' if a in 'xp' else 'L'
        pos = len(bits)-1 if direction == 'R' else 0
        for _ in range(100):
            assert q+bits[pos] not in ('E0', 'H1')
            bits[pos], d, q = rules[q+bits[pos]]
            pos += 1 if d == 'L' else -1
            if not 0 <= pos < len(bits):
                break
        assert pos == (-1 if direction == 'R' else len(bits))
        assert q == state and ''.join(bits) == words[b]
        result[q, a, direction] = b
    return result


cross = crossings()


@lru_cache(4096)
def sweep(word):
    """Move R to the left on the page. Stop on entry to the counter side."""
    left = list(word)
    right = []
    q, d = 'F', 'R'
    for _ in range(65000):
        if d == 'L' and not right:
            assert q == 'C'
            out = ''.join(left).lstrip('0')
            assert set(out) <= set('01xpy')
            return out
        if d == 'R':
            x = left.pop() if left else '0'
        else:
            x = right.pop()
        if x in '01':
            if q+x == 'H1':
                assert rules[q+x] == '1RZ'
                return None
            bit, d, q = rules[q+x]
        else:
            bit = cross[q, x, d]
        (right if d == 'R' else left).append(bit)
    raise AssertionError("Turn exceeded its finite length bound.")


def norm(w, ns, cut=15):
    """Absorb complete words next to tokens, then mark long literal powers."""
    while True:
        prior = w
        for i, (j, c) in enumerate((j, c) for j, c in enumerate(w) if c in units):
            u = units[c]
            left, right = w[:j], w[j+1:]
            while left.endswith(u):
                left = left[:-len(u)]
                ns[i] += 1
            while right.startswith(u):
                right = right[len(u):]
                ns[i] += 1
            if right.startswith(c):
                right = right[1:]
                ns[i] += ns.pop(i+1)
            if len(left)+len(right)+1 != len(w):
                w = left+c+right
                break
        if prior == w:
            break
    while True:
        for c, u in units.items():
            j = w.find(u*cut)
            if j == -1:
                continue
            n = cut
            while w.startswith(u, j+len(u)*n):
                n += 1
            ns.insert(sum(a in units for a in w[:j]), n)
            w = w[:j]+c+w[j+len(u)*n:]
            break
        else:
            return w, ns


sym = SimpleNamespace(norm=norm, evallog=ev.evallog, op=ev.op)


class Ledger:
    nvar = 0

    def rated(self, b):
        self.nvar += 1
        return fast.make(fast.Q, {self.nvar: fast.B}) - b

    @staticmethod
    def supported(seq, h, z):
        if 'oz' not in seq:
            return True
        if z or h % 2 or h < 4:
            return False
        i = count = 0
        while i < len(seq):
            if seq[i:i+2] == ['ov 2', 'ov 2']:
                i += 2
            elif seq[i:i+4] == ['ov 1', 'oz', 'op1 1', 'op1 0']:
                i += 4
                count += 1
            else:
                return False
        return count >= 2


ledger = Ledger()


class T:
    t = table

    def start(self):
        assert self.t == table
        (h, z, j, a, b), counts = sym.evallog()
        assert not z and h >= 2 and h % 2 == 0 and j >= 3
        assert all(x >= y for x, y in zip(counts, [20, 31, 21], strict=True))
        turn = sweep(P*13 + '100000110110')
        assert turn == P*13 + X*6
        return 'ok', (turn+'x'+P+'x'+P+'p', counts, (h-2, True, j+1, a, b))

    def step(self, w, ns, state, pad):
        h, z = state[:2]
        if h == 0:
            return 'ok', (w+W, ns, ev.op(state, 'ow'), 'ow')
        parts, nums = [], []
        it = iter(ns)
        for c in w:
            if c not in units:
                parts.append(c)
                continue
            n = next(it)
            u = units[c]
            if n <= 2*pad+9:
                parts.append(u*index(n))
            else:
                nums.append(n-2*pad)
                parts.extend((u*pad, c, u*pad))
        assert next(it, None) is None
        out = sweep(''.join(parts))
        if out is None:
            return 'halt', 'H1'
        if h % 2 and z:
            out += Y
            fn = 'oz'
        else:
            x = 0
            while out.endswith(X) and not out.endswith(Z):
                x += 1
                out = out[:-2]
            fn = ('op1' if h % 2 else 'ov') + ' ' + str(x)
        w, ns = norm(out, nums)
        return 'ok', (w, ns, ev.op(state, fn), fn)
