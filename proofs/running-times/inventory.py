"""Build the list of physical A-start tables and checked runtime comparisons.
No numerical ranking by lower bounds. Printed strings include the writing halt.
Original work by maxilism, CC BY 4.0.
"""
import argparse
import hashlib
from pathlib import Path
import re
from string import ascii_uppercase

D = Path(__file__).resolve().parent
WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'


def rename(s, start):
    alphabet = ascii_uppercase[:len(s.split('_'))]
    f = {x: x for x in alphabet}
    f[start] = 'A'
    f['A'] = start
    f['Z'] = 'Z'
    rows = {}
    for q, r in zip(alphabet, s.split('_')):
        rows[f[q]] = ''.join(r[i:i + 2] + f[r[i + 2]] for i in (0, 3))
    return '_'.join(rows[q] for q in alphabet)


def change(s, q, b, old, new):
    rows = s.split('_')
    i = ascii_uppercase.index(q)
    r = rows[i]
    j = 3 * b
    assert r[j:j + 3] == old
    rows[i] = r[:j] + new + r[j + 3:]
    return '_'.join(rows)


def valid(n, s):
    rows = s.split('_')
    assert len(rows) == n
    assert all(re.fullmatch(fr'(?:[01][LR][{ascii_uppercase[:n]}Z]){{2}}', r) for r in rows)
    assert s.count('Z') == 1


def generate(champions_path):
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    raw = Path(champions_path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != WIKI_SHA256:
        raise ValueError(f'wrong SHA-256 for {champions_path}')
    wiki = raw.decode('utf-8')

    def ref(n):
        row = re.search(rf'^\|(?:\[\[)?BB\({n}\)(?:\]\])?\s*\n(.*?)(?=^\|-)', wiki, re.M | re.S)[1]
        return re.search(r'\{\{TM\|([^|]+)\|', row)[1]

    machines = dict(
        line.split('\t')
        for line in (D / 'other-times/machines.tsv').read_text().splitlines()
        if line and not line.startswith('#')
    )
    core14 = '1RB1RA_1RI1RC_0LD1LG_0RE1LD_1LL1RF_1RM0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LG1LN_1RN0LH_1RK0LL'
    order = 'GABIELNJFMHKCD'
    g = {q: ascii_uppercase[i] for i, q in enumerate(order)}
    g['Z'] = 'Z'
    orig = core14.split('_')
    assert '_'.join(
        ''.join(orig[ord(q) - 65][i:i + 2] + g[orig[ord(q) - 65][i + 2]] for i in (0, 3))
        for q in order
    ) == ref(14)

    extras = {
        int(n): s
        for n, _, _, s in (line.split() for line in (D / 'extra-starts.txt').read_text().splitlines())
    }
    items = [
        (8, 'rank56', '8-state activity variant', '0RF0RC_1LC1RE_1RA0LD_0RB0LG_1LH0LH_1LE1RZ_0LC1RB_0LB1RG', '1.30*T_ref < T < 4*T_ref/3'),
        (9, 'P6_G64', 'R4_1', machines['R4_1'], 'T >= T_ref + 10*G + 50'),
        (10, 'n1', 'TEN_PARITY_STEP+', machines['TEN_PARITY_STEP+'], 'T > T_ref'),
        (11, 'C4A', 'C4D_swap', machines['C4D_swap'], 'T > T_ref'),
        (12, 'P12', 'P12[J0=1RL]@G', rename(change(ref(12), 'J', 0, '1LH', '1RL'), 'G'), 'T = T_ref + 7 + 2*K'),
        (14, 'M14_fw3x4', 'M14_S15', rename(change(change(core14, 'K', 1, '0LL', '1LM'), 'N', 0, '1RK', '0RK'), 'L'), 'T = T_ref + 15'),
        (15, 'J15_fw13', 'W2_S', machines['W2_S'], 'T > T_ref'),
    ]
    for n, p in ((16, 'J16_w2'), (17, 'J17_champ')):
        name = f'G45Q{n}'
        items.append((n, p, name + '[J1=1RI]', change(machines[name], 'J', 1, '1LI', '1RI'), 'T > T_base > T_ref'))
    items.append((18, 'roro18', '5D_0RB', machines['5D_0RB'], 'T = T_base + 1 > T_ref'))
    for n, p, v, m in [(19, 'roromachine14', 'W13@P', 59), (20, 'hzyhhzy', 'M20_S_WR@R', 2153), (21, 'hzyhhzy', 'H1 detour@S', 1855)]:
        items.append((n, p, v, extras[n], f'T >= T_ref + {m}'))

    assert len(items) == len({r[0] for r in items}) == 13
    out = ['states\treference_name\tcandidate_name\tfirst_halt_comparison\treference_A_blank\tcandidate_A_blank']
    for n, p, v, s, bound in items:
        r = ref(n)
        valid(n, r)
        valid(n, s)
        assert r != s and (p not in machines or machines[p] == r)
        out.append('\t'.join(map(str, (n, p, v, bound, r, s))))
    return '\n'.join(out) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--champions', type=Path, required=True, help='path to pinned Champions rev. 12384 snapshot')
    parser.add_argument('--check', action='store_true', help='compare generated TSV byte-for-byte with runtime-rows.tsv')
    args = parser.parse_args()
    text = generate(args.champions)
    if args.check:
        expected = (D / 'runtime-rows.tsv').read_text()
        if text != expected:
            raise SystemExit('Generated TSV differs from runtime-rows.tsv')
        print('All 13 TSV rows regenerated and matched runtime-rows.tsv byte-for-byte.')
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
