"""Independent sparse-tape replay and table cross-check for BB(21) H1 detour.
Coordinates are absolute, with origin 0. Original work by maxilism, CC BY 4.0.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'
REF_SHA256 = 'f199bd5286e10761ab091cf49031af4cbe2bc81f05b7b1e50b95dfce7691d6c2'
VAR_SHA256 = '95326ded0bc8cd869e6f01e60fb143d2e9394a292db49c0e17337964df9a7529'
HERE = Path(__file__).resolve().parent


def load_table(path):
    rows = Path(path).read_text().strip().split('_')
    assert len(rows) == 21
    assert all(re.fullmatch(r'(?:[01][LR][A-UZ]){2}', r) for r in rows)
    return {(chr(65 + i), b): row[3 * b:3 * b + 3] for i, row in enumerate(rows) for b in (0, 1)}


def check_lean_rows(ref):
    def cmd(s):
        w, d, q = s
        return f'⟨{("false", "true")[int(w)]}, .{d}, .{q}⟩'

    lines = []
    for i in range(21):
        q = chr(65 + i)
        lines.append(f'  | .{q} => some ({cmd(ref[q, 0])}, {cmd(ref[q, 1])})')
    lines.append('  | .Z => none')
    source = (HERE / 'Transfer.lean').read_text()
    code = source.split('def row : Q → Option (Cmd × Cmd)\n')[1].split('\n\n')[0]
    assert code.splitlines() == lines


def replay(tm, ticks, start='A'):
    q, x, ones, visits = start, 0, set(), 0
    for _ in range(ticks):
        bit = int(x in ones)
        visits += (q == 'H' and bit == 1)
        w, d, q = tm[q, bit]
        if w == '1':
            ones.add(x)
        else:
            ones.discard(x)
        x += 1 if d == 'R' else -1
        assert q != 'Z', 'Halted in purported live prefix'
    return visits, (q, x, ones)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--champions', type=Path, default=None)
    parser.add_argument('--hzy-ref', type=Path, default=None)
    args = parser.parse_args()

    ref_bytes = (HERE / 'reference.txt').read_bytes()
    var_bytes = (HERE / 'variant.txt').read_bytes()
    assert sha256(ref_bytes).hexdigest() == REF_SHA256
    assert sha256(var_bytes).hexdigest() == VAR_SHA256
    if args.champions is not None:
        wiki_raw = args.champions.read_bytes()
        assert sha256(wiki_raw).hexdigest() == WIKI_SHA256
        row21 = wiki_raw.decode('utf-8').split('|BB(21)\n', 1)[1].split('|-', 1)[0]
        assert re.search(r'\{\{TM\|([^|]+)\|', row21)[1] == ref_bytes.decode('utf-8').strip()
    if args.hzy_ref is not None:
        assert args.hzy_ref.read_bytes() == ref_bytes

    ref, var = load_table(HERE / 'reference.txt'), load_table(HERE / 'variant.txt')
    check_lean_rows(ref)
    assert [(key, ref[key], var[key]) for key in ref if ref[key] != var[key]] == [(('H', 1), '1RK', '0RE')]
    v241, _ = replay(ref, 241)
    assert v241 == 1
    v242, b242 = replay(ref, 242)
    assert v242 == 1 and replay(var, 244)[1] == b242
    v, boundary = replay(ref, 1_000_000)
    assert v == 927
    assert replay(var, 1_000_000 + 2 * v)[1] == boundary
    q, x, ones = boundary
    _, (qs, xs, os_) = replay(ref, 1001, start='S')
    _, (qa, xa, oa) = replay(ref, 1000, start='A')
    assert (qs, xs, os_) == (qa, xa - 1, {i - 1 for i in oa})
    print(f'Reference @1000000 and variant @1001854 agree: {q}@{x}, {len(ones)} ones.')
    print(f'{v} reference H1 visits in the prefix, giving {2*v} extra transitions.')


if __name__ == '__main__':
    main()
