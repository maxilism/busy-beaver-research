"""Finite certificates for BB(12)-BB(14). Original work: maxilism, CC BY 4.0."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
from string import ascii_uppercase as A

P = '1RB1RA_1RI1RC_0LD1LG_0RE1LD_1RZ1RF_0LL0RA_1RA0LH_1LG1LH_1RK0LJ_1LH1LI_0LL0RD_0LH1LK'
R = '1RB1RA_1RI1RC_0LD1LG_0RE1LD_1LL1RF_1RM0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LG1LN_1RN0LH_1RK0LL'
W = '1RB0LK_1RC1RB_1RD1RM_1RE0LH_1LF1RI_0LA1LG_1RL0LF_1LK1LD_1RJ0RB_1RG0LK_1LA1LK_1RZ0LF_0LN1LA_0RE1LN'
Q = P.replace('_1LH1LI_', '_1RL1LI_')
V = R.replace('_1RZ0LL_', '_1RZ1LM_').replace('_1RK0LL', '_0RK0LL')

WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'
P12_SHA256 = 'b0577f0858aa7ba74a2683c244a0ddc9905a3b74d16e51f9819391c713fb8232'
M14_SHA256 = 'dcc4514cf5a7516804434a43f9bca6dbb9fbefa45c30133da04db385edc1d1f1'


def parse(s):
    rows = s.split('_')
    states = A[:len(rows)]
    assert all(re.fullmatch(f'([01][LR][{states}Z]){{2}}', r) for r in rows)
    return {(q, b): r[b * 3:b * 3 + 3] for q, r in zip(states, rows) for b in (0, 1)}


def trace(s, q, count, head=0, tape=()):
    t = parse(s)
    ones = set(tape)
    hist = Counter()
    order = [q]
    for _ in range(count):
        b = int(head in ones)
        hist[q, b] += 1
        w, d, q = t[q, b]
        (ones.add if w == '1' else ones.discard)(head)
        head += 1 if d == 'R' else -1
        if q not in order:
            order.append(q)
    return (q, head, ones), hist, ''.join(order)


def normalize(s, start):
    n = len(s.split('_'))
    visited = trace(s, start, 250)[2]
    assert set(visited) == set(A[:n])
    t = parse(s)
    flip = t[start, 0][1] == 'L'
    rho = dict(zip(visited, A))
    rho['Z'] = 'Z'

    def tr(q, b):
        w, d, r = t[q, b]
        return w + ({'L': 'R', 'R': 'L'}[d] if flip else d) + rho[r]

    out = '_'.join(''.join(tr(q, b) for b in (0, 1)) for q in visited)
    return visited, flip, out


def coqtable(file, name):
    text = file.read_text().split('Definition ' + name + ' : TM :=', 1)[1].split('end.', 1)[0]
    vals = {}
    for q, b, w, d, r in re.findall(r'\| ([A-N]), ([01]) => (?:None|Some \(([01]), TM\.([LR]), ([A-N])\))', text):
        vals[q, int(b)] = w + d + r if w else '1RZ'
    return vals


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--champions', type=Path, required=True)
    parser.add_argument('--p12', type=Path, required=True, help='pinned BB12_P12.v')
    parser.add_argument('--m14', type=Path, required=True, help='pinned BB14_M14_fw3x4.v')
    args = parser.parse_args()

    wiki_raw = args.champions.read_bytes()
    assert hashlib.sha256(wiki_raw).hexdigest() == WIKI_SHA256
    assert hashlib.sha256(args.p12.read_bytes()).hexdigest() == P12_SHA256
    assert hashlib.sha256(args.m14.read_bytes()).hexdigest() == M14_SHA256
    wiki = wiki_raw.decode('utf-8')

    for n, s in ((12, P), (14, W)):
        assert re.search(r'^\|BB\(' + str(n) + r'\)\n.*?\n[^\n]*?\{\{TM\|([^|]+)\|', wiki, re.M)[1] == s
    for s, file, name in [(P, args.p12, 'tm'), (R, args.m14, 'tm'), (W, args.m14, 'tm_tnf')]:
        assert coqtable(file, name) == parse(s)
    for s, q in ((P, 'A'), (Q, 'G'), (R, 'G'), (R, 'L'), (V, 'L')):
        v, f, n = normalize(s, q)
        print('first visits, flip, TNF:', v, f, n)
    assert normalize(R, 'G')[2] == W
    for s in (P, Q):
        assert [slot for slot, tr in parse(s).items() if tr[2] == 'J'] == [('I', 1)] and parse(s)['I', 1] == '0LJ'
    for s in (R, V):
        assert [slot for slot, tr in parse(s).items() if tr[2] == 'K'] == [('N', 0)]
    a, ha, _ = trace(P, 'A', 12)
    g, hg, _ = trace(P, 'G', 19)
    print('12 merge:', a, g, 'J0:', ha['J', 0], hg['J', 0])
    assert hg['J', 0] == ha['J', 0]
    shift = g[1] - a[1]
    assert (a[0], {i + shift for i in a[2]}) == (g[0], g[2])
    print('shift', shift)
    c, h, _ = trace(P, 'A', 248)
    assert h['J', 0] >= 1
    print('K_J0 in first 248:', h['J', 0])
    for x in ((), (-1,), (-7, 3, 12)):
        assert trace(P, 'J', 1, tape=x)[0] == trace(Q, 'J', 3, tape=x)[0]
        for right in (False, True):
            tape = set(x) | ({1} if right else set())
            u = trace(R, 'N', 2, tape=tape)[0]
            v = trace(V, 'N', 4 if right else 2, tape=tape)[0]
            assert u[:2] == v[:2] and u[2] == (v[2] if right else v[2] | {0})
    for s in (R, V):
        assert trace(s, 'L', 1)[0] == ('G', -1, set())
    c, h, _ = trace(R, 'G', 240)
    assert h['K', 1] == 1
    print('240-step core boot: ', c, 'K1=1')
    c2, _, _ = trace(V, 'L', 243)
    assert c2 == (c[0], c[1] - 1, {x - 1 for x in c[2]})
    w13 = '1RB1RA_1RI1RC_0LD1LG_0RE1LD_0LM1RF_1RG0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LM1LK_0LG1LL'
    assert re.search(r'^\|BB\(13\)\n.*?\n[^\n]*?\{\{TM\|([^|]+)\|', wiki, re.M)[1] == w13
    assert trace(w13, 'A', 113)[0][0] != 'Z'
    ends = {}
    for q in A[1:13]:
        for j in range(1, 114):
            c = trace(w13, q, j)[0]
            if c[0] == 'Z':
                ends[q] = (j, len(c[2]))
                break
    print('13 other blank starts (moves,ones):', ends)
    assert len(ends) == 12 and max(j for j, _ in ends.values()) == 112
    print('finite certificates passed')


if __name__ == '__main__':
    main()
