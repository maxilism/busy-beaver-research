"""Move-level replay for G45Q16 and G45Q17, independent of a Coq installation.
Original work by maxilism, CC BY 4.0.
"""
import argparse
import hashlib
from pathlib import Path
import re

G45_PINS = {
    16: 'f437b8d812d8b1cf69f6a0430e25a4a9f62e8a8258295161c79f8128ed9098e2',
    17: 'f15d290616edb6966c8fbe3efb71de949a084c4f895c4764e4e6df1391eb4b43',
}
SRC = None


def set_src(path):
    global SRC
    SRC = Path(path)


def table(n, src_dir=None):
    base = Path(src_dir) if src_dir is not None else SRC
    if base is None:
        raise RuntimeError('G45 source directory not configured (pass --g45-src)')
    p = base / f'G45Q{n}.v'
    raw = p.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == G45_PINS[n], p
    src = raw.decode('utf-8')
    literal, = re.findall(r'blank A: (\S+) \*\)', src)
    rows = literal.split('_')
    assert len(rows) == n
    out = {(chr(65 + i), str(b)): row[b * 3:b * 3 + 3] for i, row in enumerate(rows) for b in range(2)}
    parsed = {(q[0], s): w + d + t[0] for q, s, w, d, t in re.findall(r'\| (\w+), ([01]) => Some \(([01]), TM\.([LR]), (\w+)\)', src)}
    assert parsed == {k: v for k, v in out.items() if v != '1RZ'} and out['N', '0'] == '1RZ'
    return out


def rl(ds):
    return ''.join('1' * d + '0' for d in ds)


def tape(left, right):  # cut before 0, left given nearest first
    return {-i - 1 for i, b in enumerate(left) if b == '1'} | {i for i, b in enumerate(right) if b == '1'}


def step(M, q, h, t):
    s = str(int(h in t))
    w, d, n = M[q, s]
    (t.add if w == '1' else t.discard)(h)
    return q + s, n, h + (1 if d == 'R' else -1)


def boot(n, b, r, src_dir=None):
    M = table(n, src_dir)
    q = 'A'
    h = 0
    t = set()
    for _ in range(b):
        _, q, h = step(M, q, h, t)
    assert q == 'F' and {i - h for i in t} == tape('001', '111110' + rl([46] + [1] * r))
    print(f'Q{n}: {b} transitions to F at {h}, digits [46]+[1]*{r}')


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--g45-src', type=Path, required=True, help='directory containing reconstructed G45Q16.v and G45Q17.v')
    args = parser.parse_args()
    set_src(args.g45_src)
    boot(16, 1087, 2)
    boot(17, 1214, 4)


if __name__ == '__main__':
    main()
