"""All-parameter action-word certificates. ISL sets are [x,y,j,k,a] -> { [p] }.
Requires libisl.so.23 (Linux/ELF ABI pin). Original work by maxilism, CC BY 4.0.
"""
import argparse
import ctypes as C
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from replay import set_src, table  # noqa: E402

lib = C.CDLL('libisl.so.23')
P = C.c_void_p
I = C.c_int
S = C.c_char_p


def fn(name, result, *args):
    f = getattr(lib, 'isl_' + name)
    f.restype = result
    f.argtypes = args
    return f


ctx = fn('ctx_alloc', P)()
parse = fn('set_read_from_str', P, P, S)
copy = fn('set_copy', P, P)
union = fn('set_union', P, P, P)
minus = fn('set_subtract', P, P, P)
inter = fn('set_intersect', P, P, P)
eq = fn('set_is_equal', I, P, P)
empty = fn('set_is_empty', I, P)
free = fn('set_free', P, P)


def points(cond):
    s = '[x,y,j,k,a] -> { [p] : x>=0 and y>=0 and j>=0 and k>=0 and a>=0 and (' + cond + ') }'
    ans = parse(ctx, s.encode())
    assert ans
    return ans


def region(h, d, v, n):  # ones in word v repeated n starting at h in direction d
    z = f'{d}*(p-({h}))'
    m = len(v)
    residues = ' or '.join(f'({z}) mod {m}={i}' for i, b in enumerate(v) if b == '1') or '0=1'
    return points(f'0<={z}<{m}*({n}) and ({residues})')


def word(h, d, blocks):
    t = points('1=0')
    for v, n in blocks:
        t = union(t, region(h, d, v, n))
        h += f'+{d * len(v)}*({n})'
    return t


def w(v):
    return (v, 1)


M = None


class Cert:
    def __init__(self, q, h, left, right, lo=None, hi=None):
        self.q = q
        self.h = str(h)
        self.t = union(word('-1', -1, left), word('0', 1, right))
        self.cost = '0'
        self.frame = points(' or '.join((['p<=' + lo] if lo else []) + (['p>=' + hi] if hi else [])) or '1=0')

    def block(self, actions, n=1):
        q = self.q
        ds = []
        r = ''
        v = ''
        for act in actions.split():
            assert act[0] == q
            s = act[1]
            b, d, q = M[q, s]
            ds.append(d)
            r += s
            v += b
        assert n == 1 or q == self.q
        assert len(set(ds)) == 1
        d = 1 if ds[0] == 'R' else -1
        h = self.h
        span = region(h, d, '1' * len(r), n)
        expected = region(h, d, r, n)
        got = inter(copy(self.t), copy(span))
        collision = inter(copy(self.frame), copy(span))
        assert empty(collision) == 1 and eq(expected, got) == 1, (actions, n, h)
        free(collision)
        free(got)
        free(expected)
        self.t = union(minus(self.t, span), region(h, d, v, n))
        self.q = q
        self.h += f'+{d * len(r)}*({n})'
        self.cost += f'+{len(r)}*({n})'

    def seq(self, s):
        for act in s.split():
            self.block(act)

    def end(self, q, h, left, right, cost):  # left/right relative to cut BEFORE specified h
        u = union(word(f'({h})-1', -1, left), word(f'({h})', 1, right))
        assert self.q == q and eq(self.t, u) == 1, (self.q, h, 'tape')
        bad = points(f'{self.cost} != {cost} or {self.h} != {h}')
        assert empty(bad) == 1, (self.cost, self.h)
        free(bad)
        free(self.frame)
        free(u)
        free(self.t)


def certify(n, src_dir=None):
    global M
    M = table(n, src_dir)
    Y = ('1', 'y')
    J = ('01', 'j')
    left = [Y, J, w('0')]
    g = '-y-2*j-2'
    c = Cert('F', 0, left, [w('010')], g, '3'); c.seq('F0 A1 C0'); c.block('D1', 'y+2'); c.seq('D0 E1 L1'); c.block('F1', 'y'); c.end('F', '2', [Y, ('01', 'j+1'), w('0')], [w('0')], '2*y+8')
    c = Cert('F', 0, left, [w('011')], g, '3'); c.seq('F0 A1 C1 G1'); c.block('B1', 'y+1'); c.block('B0 G1', 'j'); c.seq('B0'); c.end('G', g, [], [w('01'), J, ('1', 'y+1'), w('01')], 'y+2*j+6')
    for outer in [False, True]:
        c = Cert('F', 0, left + ([w('01')] if outer else []), [], hi=None if outer else '2'); c.seq('F0 A0'); c.block('I1', 'y+1'); c.block('I0 J1', 'j'); c.seq('I0 J0')
        if outer:
            c.seq('K1'); c.end('E', g, [w('1')], [w('0'), ('1', 'y+2*j+2')], 'y+2*j+6')
        else:
            c.seq('K0 L0 L1'); c.end('F', '-y-2*j', [w('001')], [('1', 'y+2*j+1'), w('0')], 'y+2*j+8')
    for inner in (False, True):
        z = 'x' if inner else 'a'
        l = [] if inner else [w('001')]
        c = Cert('H' if inner else 'F', -1 if inner else 0, l, [('1', z)], hi=z + '+1')
        if inner:
            c.seq('H0')
        c.block('F1', z); c.end('F', z, [('1', z + ('+1' if inner else ''))] + l, [], z + ('+1' if inner else ''))
    tail = 'G0 H1 N1 O1 M0 G1 B1 B0 G0 H0 F1 F1 F1 F0 A0 I1 I1 I1 I1 I1 I0 J0 K0 L0 L1'
    c = Cert('G', -1, [w('01')], [w('1'), ('01', 'j+1'), ('1', 'a+1'), w('01')], hi='a+2*j+6'); c.seq(tail); c.end('F', '-4', [w('001')], [w('111110'), ('10', 'j'), ('1', 'a+2'), w('01')], '25')
    c = Cert('G', -1, [w('01')], [('1', '3*k+4'), w('0')], hi='3*k+5'); c.seq('G0 H1'); c.block('N1 O1 M1', 'k+1'); c.seq('N1 O1 M0'); c.block('G1 B1 B0', 'k+2'); c.seq('G0'); c.end('H', '-4', [], [w('01110'), ('110', 'k+1'), w('0')], '6*k+15')
    ext = 1 if n == 16 else 2
    c = Cert('E', 0, [w('1')], [w('0'), ('1', f'3*j+{ext}')]); c.seq('E0 P1'); c.block('O1 M1 N1', 'j'); c.seq(('O0 B0' if n == 16 else 'O1 M0') + ' G1'); c.block('B1 B0 G1', 'j'); c.seq('B0 ' + tail); c.end('F', '-3', [w('001')], [w('111110'), ('110', 'j')] + ([w('10')] if n == 16 else []), '6*j+31')
    c = Cert('E', 0, [w('1')], [w('0'), ('1', '3*j+3')]); c.seq('E0 P1'); c.block('O1 M1 N1', 'j'); c.seq('O1 M1 N0'); c.end('Z', '3*j+5', [w('101'), ('101', 'j'), w('001')], [], '3*j+5')


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--g45-src', type=Path, required=True, help='directory containing reconstructed G45Q16.v and G45Q17.v')
    args = parser.parse_args()
    set_src(args.g45_src)
    for n in (16, 17):
        certify(n)
        print(f'Q{n}: universal move-word checks OK')


if __name__ == '__main__':
    main()
