"""Check literal identities across 19-21 proofs and exact one-move changed starts.
Original work by maxilism, CC BY 4.0.
"""
import argparse
import hashlib
from pathlib import Path
import re
import runpy

D = Path(__file__).resolve().parent
WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'


def generate(champions_path):
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    raw = Path(champions_path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != WIKI_SHA256:
        raise ValueError(f'wrong SHA-256 for {champions_path}')
    wiki = raw.decode('utf-8')
    read = lambda path: (D / path).read_text().strip()
    ns = lambda p: runpy.run_path(str(D / p))
    r19 = ns('reference19/windows.py')['TABLE']
    p19 = ns('bb19/proof.py')
    p20 = ns('pair20.py')
    r21, v21 = (read('bb21/' + s + '.txt') for s in ('reference', 'variant'))
    assert r19 == p19['REF']
    lines = []
    for n, r, v, start in ((19, r19, p19['ALT'], 'P'), (20, p20['REFERENCE'], p20['VARIANT'], 'R'), (21, r21, v21, 'S')):
        row = wiki.split(f'|BB({n})\n', 1)[1].split('|-', 1)[0]
        assert re.search(r'\{\{TM\|([^|]+)\|', row)[1] == r
        assert v.split('_')[ord(start) - 65][:3] == '0LA'
        names = 'ABCDEFGHIJKLMNOPQRSTU'[:n]
        assert len(v.split('_')) == len(names)
        rename = dict(zip(names, names))
        rename['Z'] = 'Z'
        rename['A'], rename[start] = start, 'A'
        rows = {}
        for q, rrow in zip(names, v.split('_')):
            rows[rename[q]] = ''.join(rrow[i:i + 2] + rename[rrow[i + 2]] for i in (0, 3))
        candidate = '_'.join(rows[q] for q in names)
        assert candidate[:3] == '0L' + start
        for q, rrow in zip(names, v.split('_')):
            for i in (0, 3):
                assert rows[rename[q]][i:i + 3] == rrow[i:i + 2] + rename[rrow[i + 2]]
        lines.append(f'{n} {start} +1 {candidate}')
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--champions', type=Path, required=True)
    parser.add_argument('--check', action='store_true', help='compare output against extra-starts.txt')
    args = parser.parse_args()
    text = generate(args.champions)
    if args.check:
        expected = (D / 'extra-starts.txt').read_text()
        if text != expected:
            raise SystemExit('Generated alternate starts differ from extra-starts.txt')
        print('Alternate starts (19@P, 20@R, 21@S) matched extra-starts.txt byte-for-byte.')
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
