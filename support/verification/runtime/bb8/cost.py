"""Infer affine window costs from unit increments, then check them on the full
unbounded domains with the published rank56 crossing-sequence gluing certificate.
Original work by maxilism, CC BY 4.0.
"""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
rank56_dir = here.parents[1] / 'bb-8-2/rank56'
if not (rank56_dir / 'certificate.py').is_file():
    raise FileNotFoundError(f'missing rank56 certificate at {rank56_dir}')
sys.path.insert(0, str(here))
sys.path.insert(0, str(rank56_dir))
from verify_activity import R, S  # noqa: E402
import certificate as c  # noqa: E402


def lowered(s):
    h = s.index('|')
    w = list(s)
    assert w[h - 1] == '1'
    w[h - 1] = '0'
    return ''.join(w)


def material(table):
    return {
        (chr(65 + i), str(j)): (z[3 * j], 1 if z[3 * j + 1] == 'R' else -1, z[3 * j + 2])
        for i, z in enumerate(table.split('_'))
        for j in range(2)
    }


def costs(row, args, table, debt):
    before = row.before(*args)
    after = row.after(*args)
    b = list((lowered(before) if debt else before).replace('|', ''))
    h = before.index('|')
    q = 'F'
    rx = 0
    nt = 0
    raw = material(table)
    for j in range(1600):
        assert 0 <= h < len(b) and q != 'Z'
        nt += int(q == 'A')
        b[h], d, q = raw[q, b[h]]
        h += d
        rx += (q == 'F')
        if rx == row.returns:
            assert ''.join(b[:h]) + '|' + ''.join(b[h:]) == (lowered(after) if debt else after), (row.name, table, args)
            return j + 1, nt
    raise RuntimeError('cost simulation did not reach expected returns')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    rows = c.ROWS
    for tab, debt in [(R, False), (S, True)]:
        rules = []
        for r in rows:
            f = r.floor
            v = costs(r, f, tab, debt)[0]
            s = [costs(r, tuple(x + (i == j) for i, x in enumerate(f)), tab, debt)[0] - v for j in range(len(f))]
            k = v - sum(x * y for x, y in zip(f, s))
            print(('slow' if debt else 'published'), r.name, k, s)
            fun = lambda *a, k=k, s=s: k + sum(x * y for x, y in zip(a, s))
            fr = lambda *a, r=r: lowered(r.before(*a))
            to = lambda *a, r=r: lowered(r.after(*a))
            rules.append(r._replace(steps=fun, before=fr if debt else r.before, after=to if debt else r.after))
        c.TABLE = material(tab)
        c.ROWS = tuple(rules)
        c.certify()
