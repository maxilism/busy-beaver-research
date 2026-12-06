"""Finite syntactic audit for the 10-state path-cost induction in clock10/NOTE.md.
Original work by maxilism, CC BY 4.0.
"""
import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
import re

WIKI_SHA256 = '97250737e2d85a493e0bad3815dffb73d7afee95aaab88fed15edbdb2291fd19'
BLANKRUN_SHA256 = '310d912c392fa24e0e3ba8df4778a663434dc4454d36f172e67cd55ec2003b2e'
N1_PINS = [
    ('BB10_n1.v', '2731f80df304ac0a487cd58ad05ba8d65a51deee5f59ed0a985a10857b59d68b'),
    ('BB10_n1_bound.v', '1090e9b6aa1021304733b9eda52d2d9af140303d1ff7980cd6237d2e1384a9dc'),
    ('BB10_n1_fgh.v', '9fb909d804ca7d9f3d616f4226b5da23e56dd0aa4b92bb2d626d9458eecfb4d8'),
    ('BB10_n1_exact.v', '67d8987b4e074365cfacbf8a76574935aeb96da4fabbba8b028c257157ad1a46'),
]


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--n1-dir', type=Path, required=True, help='directory with pinned BB10_n1*.v sources')
    parser.add_argument('--blankrun', type=Path, required=True, help='path to support/verification/bb-x-2/ten-parity/BlankRun.v')
    parser.add_argument('--champions', type=Path, required=True, help='path to pinned Champions rev. 12384 snapshot')
    args = parser.parse_args()

    for fname, digest in N1_PINS:
        fpath = args.n1_dir / fname
        assert sha256(fpath.read_bytes()).hexdigest() == digest, fpath
    assert sha256(args.blankrun.read_bytes()).hexdigest() == BLANKRUN_SHA256, args.blankrun
    wiki_bytes = args.champions.read_bytes()
    assert sha256(wiki_bytes).hexdigest() == WIKI_SHA256, args.champions

    s = (args.n1_dir / 'BB10_n1.v').read_text()
    tp_text = args.blankrun.read_text()
    for needed in ('Lemma n1_upper_lt_f_omega_44', 'Lemma f_omega_44_lt_half', 'Theorem ten_parity_step_plus_bisim'):
        assert needed in tp_text, needed

    part = s[s.index('Lemma cr_AR'):s.index('Lemma EV_HALT_halted')].strip()
    ps = list(re.finditer(r'Lemma (\w+) : forall ([\w ]+), (.*?) -->[+*] (.*?)\.\s*Proof\.(.*?)Qed\.', part, re.S))
    assert len(ps) == part.count('Lemma ') == 443
    rank = {}
    deg = {}
    tm = '1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LI0LC_0RG1LD_1RH1LG_1LC0RG_0LJ0LI_1RZ0LC'
    assert tm in wiki_bytes.decode('utf-8')
    plus = '1RE1LG_0LB1LD_1LH1LA_0LB0LC_1RD1RF_0RE1RG_0RF1RE_1RC1LI_0LJ0LH_1RZ1LB'
    for text, var, lit in [(s, 'tm', tm), (tp_text, 'tm_plus', plus)]:
        definition = text.split('Definition ' + var + ' : TM :=', 1)[1].split('end.', 1)[0]
        for i, row in enumerate(lit.split('_')):
            for bit in (0, 1):
                a = row[3 * bit:3 * bit + 3]
                val = ('None' if a == '1RZ' else 'Some (' + ', '.join(a) + ')')
                assert f'| {chr(65 + i)}, {bit} => {val}' in definition

    for obj in ps:
        name, qargs, left, right, body = obj.groups()
        qargs = qargs.split()
        refs = []
        cost = 0
        shapes = []
        for conf in [left, right]:
            exp = set()
            tails = set()
            fixed = weight = 0
            sides = re.split(r'(?:<\{\{[A-J]\}\}|\{\{[A-J]\}\}>)', conf)
            assert len(sides) == 2
            for side in sides:
                side = side.strip().strip('()')
                while m := re.match(r'([01]) >> |\[([01;]+)\]\^\^(\w+) \*> ', side):
                    if m[1]:
                        fixed += 1
                    else:
                        assert '1' in m[2]
                        exp.add(m[3])
                        weight += len(m[2].split(';'))
                    side = side[m.end():]
                assert side in ['l', 'r', 'const 0']
                tails.add(side)
            assert fixed <= 72 and weight <= 27
            shapes.append((exp, tails - {'const 0'}))
        e, t = shapes[0]
        assert set(qargs) == e | t and not e & t
        assert shapes[1][0] <= e and shapes[1][1] <= t
        loop = 'induction' in body
        if name.startswith('cr_'):
            _, qd, x, y = name.split('_')
            q, d = qd
            tape = list(x if d == 'R' else x[::-1])
            i = 0 if d == 'R' else len(x) - 1
            for _ in range(12):
                a = tm.split('_')[ord(q) - 65][3 * int(tape[i]):][:3]
                tape[i], move, q = a
                i += (1 if move == 'R' else -1)
                if i not in range(len(x)):
                    break
            assert q == qd[0] and i == (len(x) if d == 'R' else -1) and ''.join(tape) == (y[::-1] if d == 'R' else y)
            assert '[' + ';'.join(x) + ']^^n' in left and '[' + ';'.join(y) + ']^^n' in right and loop
            mark = ('{{' + q + '}}>' if d == 'R' else '<{{' + q + '}}')
            assert mark in left and mark in right
        elif loop:
            n, i, *rest = qargs
            assert n in e and i in e
            b = ' '.join(body.split())
            m = re.fullmatch(
                r'induction (\w+); intros\. - finish_norm\. - follow \((\w+) ([\w ]+)\)\. follow \(IH(\w+) \(S (\w+)\)([\w ]*)\)\. finish_norm\.',
                b,
            )
            assert m and m[1] == n == m[4] and m[5] == i and m[6].split() == rest
            refs.append(m[2])
        else:
            for cmd in map(str.strip, body.split('.')):
                if m := re.fullmatch(r'do (\d+) step', cmd):
                    cost += int(m[1])
                elif m := re.fullmatch(r'follow \(?(\w+).*', cmd, re.S):
                    refs.append(m[1])
                elif m := re.fullmatch(r'eapply progress_evstep_trans; \[apply (\w+) \|\]', cmd):
                    refs.append(m[1])
                elif cmd == 'eapply progress_intro; [prove_step | simpl_tape]':
                    cost += 1
                else:
                    assert re.fullmatch(
                        r'(?:|intros|finish_norm|simpl app|repeat rewrite \(align_lpow(?:_const)? [01] \[[01;]+\]\))',
                        cmd,
                    ), cmd
        assert cost + len(refs) <= 1024
        rank[name] = 1 + max([rank[x] for x in refs] + [0])
        deg[name] = int(loop) + max([deg[x] for x in refs] + [0])
    assert max(rank.values()) == 8 and max(deg.values()) == 2
    assert deg['PASS'] == deg['PRO'] == 1
    print('443 interfaces/bodies; maximum call height 8, loop depth 2. All 11 generic crossings replayed.')

    def B(a, *ts):
        return 2 * a + 2 + sum(2 * t + 1 for t in ts)

    for a, k, m, n, p, r, w in product(range(2), repeat=7):
        far = 5 * (k + 2) + 11 + 3 * m + 3 + 2
        pairs = [
            (B(a, 3 + p), B(2 * a + 8, p)),
            (B(a, 3 + p) + 3 * (n + 1), B(4, p, a + 3) + 3 * n),
            (B(a) + 3 * (n + 1), B(6, 2, 0) + 3 * (2 * a + 4 + n)),
            (B(a, 2, 0) + 3 * (m + 5 + n + 2), B(4, 2, 5, 0, 0, 0, a + 3) + 3 * (m + n)),
            (B(a, 5, 0, 0, 2) + 5 * k + 3 * (m + 6 + n), B(6, 5, 0, 0, 0, 1, a + 3) + 5 * (k + 2) + 3 * (m + n)),
            (B(r + 1, 5, 0, 0, 0, 1, 1 + 3 * p, 0) + 5 * k + 3 * (m + 6 + w + 1), far + B(4, 2, r + 2) + 3 * (w + 2 * p + 2)),
            (far + B(a, 2, 2) + 3 * w, B(6, 5, 0, 0, a + 5) + 5 * (k + 2) + 3 * (m + w)),
            (B(r + 1, 5, 0, 0, 3 * p, 0) + 5 * k + 3 * (m + 2 + w + 1), B(4, 5, 0, 0, r + 2) + 5 * k + 3 * (m + w + 2 * p + 2)),
            (B(r + 1, 5, 1, 0, 0, 0, 1, 1 + 3 * p, 0) + 5 * (k + 6) + 3 * (w + 1), 44 + 5 * k + B(4, r + 3) + 3 * (w + 2 * p + 2)),
        ]
        assert [b - a0 for a0, b in pairs] == [2 * a + 10, 6, 4 * a + 27, 7, 10, 6, 10, 6, 6]
    print('All nine affine word-length increments checked on the transcribed rules.')


if __name__ == '__main__':
    main()
