"""Independent finite checks for 8-11 and 15-18 machines, prefixes, and suffixes.
Original checks, maxilism, CC BY 4.0. No external packages.
"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re

WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'


def table(s):
    return {(chr(65 + i), b): r[3 * b:3 * b + 3] for i, r in enumerate(s.split('_')) for b in (0, 1)}


def run(m, k, q='A', h=0, t=()):
    t = set(t)
    c = Counter()
    for _ in range(k):
        b = int(h in t)
        c[q, b] += 1
        bit, d, q = m[q, b]
        (t.add if bit == '1' else t.discard)(h)
        h += 1 if d == 'R' else -1
    return (q, h, t), c


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--champions', type=Path, required=True)
    args = parser.parse_args()

    here = Path(__file__).resolve().parent
    rows = dict(line.split() for line in (here / 'machines.tsv').read_text().splitlines() if line and not line.startswith('#'))
    w = args.champions.read_bytes()
    assert hashlib.sha256(w).hexdigest() == WIKI_SHA256
    for n, name in zip((8, 9, 10, 11, 15, 16, 17, 18), 'rank56 P6_G64 n1 C4A J15_fw13 J16_w2 J17_champ roro18'.split()):
        assert re.search(r'\|(?:\[\[)?BB\(' + str(n) + r'\)(?:\]\])?\n[^\n]*\n[^\n]*?\{\{TM\|([^|]+)', w.decode('utf-8'))[1] == rows[name]

    # Bind local candidates to the repository's published binary verification tree (fail loudly if missing).
    kit = here.parents[1] / 'binary'
    assert kit.is_dir(), f'missing sibling productivity tree: {kit}'
    for f, names in [
        ('productivity-16-17/README.md', 'G45Q16 G45Q17'),
        ('activity-15/README.md', 'W2 W2_S'),
        ('four-rounds-18/README.md', '5D 5D_0RB roro18 R18c'),
        ('ten-parity/ten-parity.tex', 'M10'),
        ('productivity-16-17/historical/BB17_G12_S.v.in', 'G12_S'),
        ('productivity-16-17/historical/BB17_G12.v.in', 'G12'),
        ('productivity-16-17/historical/BB16_G6_S.v.in', 'G6_S'),
        ('productivity-16-17/machines/BB16_G6.v.in', 'G6'),
    ]:
        text = (kit / f).read_text()
        for name in names.split():
            assert rows[name] in text, (f, name)

    def blank(name, k):
        return run(table(rows[name]), k)[0]

    for a, i, b, j in [
        ('P6_G64', 535, 'R4_1', 585),
        ('M10', 124, 'TEN_PARITY_STEP+', 128),
        ('W2', 71, 'W2_S', 73),
        ('G6', 167, 'G6_S', 181),
        ('G12', 283, 'G12_S', 313),
    ]:
        assert blank(a, i) == blank(b, j)
    assert blank('rank56', 35243) == ('A', 227, {i - 22 for i, c in enumerate('11' + '01' * 9 + '1' * 226 + '011') if c == '1'})

    for out, perm, flip in [('C4D_TNF', 'EFGABCDHIJK', True), ('C4D_swap', 'DBCAEFGHIJK', False)]:
        mp = dict(zip('ABCDEFGHIJKZ', perm + 'Z'))
        m = table(rows[out])
        assert mp['D'] == 'A'
        for (q, b), (v, d, z) in table(rows['C4A']).items():
            if flip and z != 'Z':
                d = {'L': 'R', 'R': 'L'}[d]
            assert m[mp[q], b] == v + d + mp[z]

    for name, k in [('G45Q16', 1087), ('G45Q17', 1214)]:
        base = table(rows[name])
        slow = base | {('J', 1): '1RI'}
        assert [(q, b, v) for (q, b), v in base.items() if v[2] == 'J'] == [('I', 0, '1LJ')]
        (q, h, t), c = run(base, k)
        visits = c['J', 1]
        assert visits > 0
        assert (len(t), visits) == {'G45Q16': (54, 2), 'G45Q17': (56, 5)}[name]
        assert run(slow, k + 2 * visits)[0] == (q, h, t)
        print(name, 'boot cost, marks, slack, #J1:', k, len(t), k - len(t), visits)
        for j in range(65):
            B = 3 * j + 3
            init = {-1, *range(1, B + 1)}
            (q, h, t), _ = run(base, B + 2, 'E', 0, init)
            assert q == 'Z' and h == B + 2 and len(t) == 2 * j + 3
            assert t == {-1, B + 1, *range(2, B + 1, 3), *range(4, B + 1, 3)}

    for name, k, slack in [('G6', 167, 153), ('G6_S', 181, 167), ('G12', 283, 262), ('G12_S', 313, 292), ('W2', 71, 62), ('W2_S', 73, 64)]:
        assert k - len(blank(name, k)[2]) == slack
        for j in range(65):
            B = 3 * j + (2 if name.startswith('W') else 3)
            (q, h, t), _ = run(table(rows[name]), B + 2, 'E', 0, {-1, *range(1, B + 1)})
            assert (q, h, len(t)) == ('Z', B + 2, 2 * j + 3)

    print('wiki, binary bindings, finite synchronized prefixes, suffix and C4 permutations OK')


if __name__ == '__main__':
    main()
