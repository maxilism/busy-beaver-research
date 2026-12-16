"""Table identity and the small pieces of the 19-state reference refill proof,
independently of Coq. Original work by maxilism, CC BY 4.0.
"""
import argparse
import hashlib
from pathlib import Path
import re

TABLE = (
    '1LB0LM_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1LE_1RH1RI_0RH0RC_0RJ1RH_'
    '1RZ0RK_1LS1RL_1RK1RJ_1LA1LM_0LA0RO_0LC1RP_0LA1RN_0LR1LA_0RI1LR_0LS0LA'
)
WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'
rows = TABLE.split('_')


def action(q, b):
    return rows[ord(q) - 65][3 * b:3 * b + 3]


def check_source(core_path):
    src = Path(core_path).read_text().split('Definition ref19 : TM :=')[1].split('end.')[0]
    pairs = re.findall(r'\| New18.BB182\.(\w+), ([01]) => Some \(([01]), TM\.([LR]), New18.BB182\.(\w+)\)', src)
    def label(s): return 'S' if s == 'Tag' else s
    assert len(pairs) == 38 and '| Z, _ => None' in src
    for i, (q, b, w, d, p) in enumerate(pairs):
        assert (label(q), int(b)) == (chr(65 + i // 2), i % 2)
        assert w + d + label(p) == action(label(q), int(b))


def window(word, q, h, steps):
    tape = list(word)
    for _ in range(steps):
        assert 0 <= h < len(tape)  # no implicit blanks at either end
        w, d, q = action(q, int(tape[h]))
        tape[h] = w
        h += 1 if d == 'R' else -1
    return ''.join(tape), q, h


def checks(core_path, champions_path=None):
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    check_source(core_path)
    if champions_path is not None:
        raw = Path(champions_path).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == WIKI_SHA256
        wiki_row = raw.decode('utf-8').split('|BB(19)\n', 1)[1].split('|-', 1)[0]
        assert re.search(r'\{\{TM\|([^|]+)\|', wiki_row)[1] == TABLE
    assert window('111', 'J', 0, 3) == ('011', 'J', 3)
    assert window('0110', 'M', 3, 3) == ('0101', 'M', 0)
    edges = [
        (10, '1', 20, 1, 1, '011'),
        (11, '011', 24, 2, 1, '111'),
        (11, '111', 30, 2, 3, '01'),
        (10, '01', 20, 1, 1, '0101'),
        (11, '0101', 24, 2, 1, '1101'),
    ]
    for b, w, t, h, e, v in edges:
        src = '1' * b + '0' + w + '000'
        out = '010' + '110' * h + '1' * e + '00' + v
        assert window(src, 'J', 0, t) == (out.ljust(len(src), '0'), 'M', 0)
    assert window('1' * 11 + '011010', 'J', 0, 15) == ('01101101101111110', 'Z', 15)
    print('literal table and local windows OK')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--core', type=Path, required=True, help='path to reconstructed Core.v')
    parser.add_argument('--champions', type=Path, default=None, help='optional path to Champions rev. 12384 snapshot')
    args = parser.parse_args()
    checks(args.core, args.champions)


if __name__ == '__main__':
    main()
