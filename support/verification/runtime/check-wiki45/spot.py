"""Concrete discriminators for J16_w2 and J17_champ, from wiki literals only.
No project-module imports. Original work by maxilism, CC BY 4.0.
"""
import argparse
import hashlib
from pathlib import Path
import re

WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'


def rl(ds):
    return ''.join('1' * d + '0' for d in ds)


def bits(left, right):
    return {-1 - i for i, x in enumerate(left) if x == '1'} | {i for i, x in enumerate(right) if x == '1'}


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--champions', type=Path, required=True)
    args = parser.parse_args()
    raw = args.champions.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == WIKI_SHA256
    wiki = raw.decode('utf-8')

    def march(n, q, L, R, cost):
        rows = re.search(rf'^\|BB\({n}\)$.*?\{{\{{TM\|([^|]+)', wiki, re.M | re.S)[1].split('_')
        h = 0
        tape = bits(L, R)
        for _ in range(cost):
            row = rows[ord(q) - 65]
            i = 3 * (h in tape)
            w, d, q = row[i:i + 3]
            (tape.add if w == '1' else tape.discard)(h)
            h += 1 if d == 'R' else -1
        return q, {i - h for i in tape}

    for n in (16, 17):
        a, seed, enter = (5, 3, 6 * 1 + 15) if n == 16 else (4, 2, 6 * 1 + 13)
        x = seed + 4
        v = 2 + 4 * (x + 2)
        inner_cost = 2 * seed + 9 + (2 * x + 9 + 2 * x + 12) + sum(2 * (2 + 4 * i) + 9 for i in range(x + 2))
        time = a + a + 6 + enter + inner_cost + 2 * v + 10 + 2 * (2 * v + 12)
        acc = v + 6
        assert march(n, 'F', '001', rl([a, 3, 5, 1]), time) == ('F', bits('001', rl([acc, 2, 5, 1])))
        reset = 25 if n == 16 else 26
        cost = a + 3 * (2 * a + 8) + (a + 6 + 6) + reset
        assert march(n, 'F', '001', rl([a, 1, 1, 1, 4, 6]), cost) == ('F', bits('001', rl([a, 1, 1, a + 2, 3, 6])))
        k = 7
        b, cost, ds = (3 * k + 9, 6 * k + 56, [5, 3] + [2] * k) if n == 16 else (3 * k + 7, 6 * k + 42, [4, 1] + [2] * (k + 1))
        assert march(n, 'E', '1', '0' + '1' * b, cost) == ('F', bits('001', rl(ds)))
        b, cost = (3 * k + 4, 9 * k + 28) if n == 16 else (3 * k + 6, 3 * k + 8)
        preL = '10' + '011' * (k + 1) + '001' if n == 16 else '101' * k + '10101001'
        assert march(n, 'E', '1', '0' + '1' * b, cost - 1) == ('O', bits(preL, ''))
        assert march(n, 'E', '1', '0' + '1' * b, cost) == ('Z', bits('1' + preL, ''))
        print(f'J{n}: level-0 {a} -> {acc} costs {time}; reset after 3 units, refill and halt pass')


if __name__ == '__main__':
    main()
