"""Finite checks for the 15-state charged decrement tree in clock15/NOTE.md.
Original work by maxilism, CC BY 4.0.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from rules import J, W, rows, check, action  # noqa: E402

WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'
PINS = {
    'BB15_J15_fw13': '37c869ee26a2c04fdab436a474472f3d70cd30154cb3905340358dc4056cd6a3',
    'BB15_W2_cmp': '5a30d27b33ce46f06a2ce5216e867654d146572ce760aba740711d929f92551b',
    'BB15_W2_S': '5cbb780e6634e91c2c37ea09d35460e0b35ce6fb0f7c2d722eac95496e0a7751',
    'BB15_W2': '2676fc38257dbd459d80b13316c02203415e6600c5afc410ae2f3f0a4f808fda',
    'JZ_UB': 'e4328e780a4a7883716d72e24173a248addf079b95aa2025a62aeb9e849edbc7',
    'Joined15': '5f22aeaa864bb5cfefc20820531b5f8e5380cb859db576410f5bdc20aca148e7',
}


def co(p, a, ds):
    cells = '100' + '1' * a + '0' + ''.join('1' * d + '0' for d in ds)
    return {p - 3 + i for i, b in enumerate(cells) if b == '1'}


def micro(q, p, t, n):
    for _ in range(n):
        w, d, q = action(q, str(int(p in t)))
        (t.add if w == '1' else t.discard)(p)
        p += 1 if d == 'R' else -1
    return q, p, t


def P(y): return 2 * y + 8
def E(j, y): return y + 2 * j + 6
def X(j, y): return y + 2 * j + 8


def inner(m, x):
    y = x + 1
    cost = y + m * P(y) + E(m, y) + 1
    if not m:
        return x + 4, cost
    v = 2
    for _ in range(x + 2):
        v, t = inner(m - 1, v)
        cost += t
    return v, cost


def outer(m, a):
    cost = a + m * P(a) + E(m, a)
    if m:
        cost += 26
        v = 4
        for _ in range(a + 1):
            v, t = outer(m - 1, v)
            cost += t
        return v, cost
    assert a % 3 == 1
    c = a // 3
    n = c + 1
    cost += 6 * c + 13
    v = 2
    for i in range(n):
        v, t = inner(i, v)
        cost += t
    y = v + 1
    return v + 2 * n + 2, cost + y + n * P(y) + X(n, y)


def j15_symbolic_spec():
    a = 4
    cost = 1012
    for m in range(14):
        a, t = outer(m, a)
        cost += t
    assert (a + 29) % 3 == 0
    return cost + a + 14 * P(a) + X(14, a) + a + 29 + 1


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--w2-src', type=Path, required=True, help='directory with exported W2 BB8/*.v sources')
    parser.add_argument('--champions', type=Path, required=True, help='path to pinned Champions rev. 12384 snapshot')
    args = parser.parse_args()

    def source(k):
        return (args.w2_src / (k + '.v')).read_bytes()

    for k, d in PINS.items():
        got = sha256(source(k)).hexdigest()
        assert got == d, (k, got, d)

    for k, m in [('BB15_J15_fw13', J), ('BB15_W2_S', W)]:
        text = source(k).decode().split(' : TM :=', 1)[1].split('end.', 1)[0].replace('BB152.', '')
        pairs = re.findall(r'\|\s*([A-O]),\s*([01])\s*=>\s*(?:Some\s*\(([01]),\s*TM\.([LR]),\s*([A-O])\)|(None))', text)
        assert len(pairs) == 30
        for i, (q, b, w, d, v, none) in enumerate(pairs):
            assert (ord(q) - 65) * 2 + int(b) == i
            assert (w + d + v if not none else '1RZ') == m.split('_')[i // 2][3 * (i % 2):][:3]

    wiki_raw = args.champions.read_bytes()
    assert sha256(wiki_raw).hexdigest() == WIKI_SHA256
    assert '{{TM|' + J + '|halt}}' in wiki_raw.decode('utf-8').split('|BB(15)\n', 1)[1].split('|-', 1)[0]

    for k, row in rows.items():
        check(k, *row)

    q, p, t = micro('A', 0, set(), 1012)
    assert (q, p, t) == ('F', -44, co(-44, 4, [2] * 14))

    expected = {
        'pass': (P(0), {'y': 2}),
        'big': (E(0, 0), {'y': 1, 'j': 2}),
        'inner-end': (X(0, 0), {'y': 1, 'j': 2}),
        'outer-end': (X(0, 0), {'y': 1, 'j': 2}),
        'expand': (13, {'c': 6}),
        'reset': (26, {}),
        'inner-enter': (1, {'x': 1}),
        'outer-enter': (0, {'a': 1}),
        'inner-turn': (1, {}),
        'finish': (1, {'k': 3}),
    }
    for name, (_, program, _) in rows.items():
        base = 0
        coeff = {}
        for block in program.split():
            seq, _, var = block.partition('^')
            size = len(seq) // 2
            if var:
                coeff[var] = coeff.get(var, 0) + size
            else:
                base += size
        assert (base, coeff) == expected[name]

    v, n = outer(0, 4)
    q, p, t = micro('F', 0, co(0, 4, [2]), n)
    assert (q, t) == ('F', co(p, v, [1])) and v == 40
    print('Pins and literals OK; 10 parametric action rows OK; boot at 1012, p=-44; outer(0,4) =', (v, n))


if __name__ == '__main__':
    main()
