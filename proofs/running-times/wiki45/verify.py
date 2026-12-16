"""All-parameter local action-word checks for J16_w2 and J17_champ.
Run with python3 -IB (not -O); no writes outside temp dirs.
Original work by maxilism, CC BY 4.0.
"""
import argparse
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
sys.path.insert(0, str(here.parent / 'clock45'))
from check import configure, machine, r, sim, tape  # noqa: E402
import certificate as C  # noqa: E402
from certificate import Cert, w  # noqa: E402


def core(n):
    C.M = M = machine(n)
    u, v = ('G', 'A') if n == 16 else ('Q', 'G')
    Y = ('1', 'y')
    J = ('01', 'j')
    left = [Y, J, w('0')]
    g = '-y-2*j-2'
    c = Cert('F', 0, left, [w('010')], g, '3'); c.seq('F0 B1 C0'); c.block('D1', 'y+2'); c.seq('D0 E1 L1'); c.block('F1', 'y'); c.end('F', '2', [Y, ('01', 'j+1'), w('0')], [w('0')], '2*y+8')
    c = Cert('F', 0, left, [w('011')], g, '3'); c.seq(f'F0 B1 C1 {u}1'); c.block(v + '1', 'y+1'); c.block(f'{v}0 {u}1', 'j'); c.seq(v + '0'); c.end(u, g, [], [w('01'), J, ('1', 'y+1'), w('01')], 'y+2*j+6'); assert M[u, '0'] == '1LH'
    for outer in [False, True]:
        c = Cert('F', 0, left + ([w('01')] if outer else []), [], hi=None if outer else '2'); c.seq('F0 B0'); c.block('I1', 'y+1'); c.block('I0 J1', 'j'); c.seq('I0 J0')
        if outer:
            c.seq('K1'); c.end('E', g, [w('1')], [w('0'), ('1', 'y+2*j+2')], 'y+2*j+6')
        else:
            c.seq('K0 L0 L1'); c.end('F', '-y-2*j', [w('001')], [('1', 'y+2*j+1'), w('0')], 'y+2*j+8')
    for key in ('inner-enter', 'outer-enter'):
        r.action = lambda q, b: M[q, b]
        r.check(key, *r.rows[key])
    if n == 16:
        tail = 'G0 H1 N1 O1 M0 G1 A1 A0 G0 H0 F1 F1 F1 F0 B0 I1 I1 I1 I1 I1 I0 J0 K0 L0 L1'
        c = Cert('G', -1, [w('01')], [w('1'), ('01', 'j+1'), ('1', 'a+1'), w('01')], hi='a+2*j+6'); c.seq(tail); c.end('F', '-4', [w('001')], [w('111110'), ('10', 'j'), ('1', 'a+2'), w('01')], '25')
        c = Cert('G', -1, [w('01')], [('1', '3*k+4'), w('0')], hi='3*k+5'); c.seq('G0 H1'); c.block('N1 O1 M1', 'k+1'); c.seq('N1 O1 M0'); c.block('G1 A1 A0', 'k+2'); c.seq('G0'); c.end('H', '-4', [], [w('01110'), ('110', 'k+1'), w('0')], '6*k+15')
    else:
        for key, length in [('expand', (6, 13)), ('reset', (0, 26))]:
            l, p, e = r.rows[key]
            l, p, e = (s.replace('A', 'Q') for s in (l, p, e))
            r.check(key, l, p, e)
            wt = [0, 0]
            for b in p.split():
                wt[0 if '^' in b else 1] += len(b.split('^')[0]) // 2
            assert tuple(wt) == length


def endcaps(n):
    def begin(B):
        return Cert('E', 0, [w('1')], [w('0'), ('1', B)])

    if n == 16:
        c = begin('3*k+9'); c.seq('E0 M1'); c.block('N1 O1 M1', 'k+2'); c.seq('N1 O1 M0'); c.block('G1 A1 A0', 'k+3'); c.seq('G0 H1 N1 O1 M1 N0 P1 I0 J0 K1 E0 M1 N1 O1 M0 G1 A1 A0 G0 H1 N1 O1 M1 N0 P0 B0 I0 J1 I1 I0 J1 I0 J0 K0 L0 L1'); c.end('F', '0', [w('001')], [w('1111101110'), ('110', 'k')], '6*k+56')
        c = begin('3*k+4'); c.seq('E0 M1'); c.block('N1 O1 M1', 'k+1'); c.seq('N0 P0 B0'); c.block('I0 J1 I1', 'k+1'); c.seq('I0 J0 K1 E0 M1'); c.block('N1 O1 M1', 'k+1'); c.seq('N0 P1 I0 J0 K1 E0 M1 N1 O0'); c.end('Z', '3*k+8', [w('110'), ('011', 'k+1'), w('001')], [], '9*k+28')
    else:
        c = begin('3*k+7'); c.seq('E0 P1 A1 H1'); c.block('O1 M1 N1', 'k+1'); c.seq('O1 M0'); c.block('Q1 G1 G0', 'k+1'); c.seq('Q1 G0 Q1 G0 Q0 H1 O1 M1 N0 Q0 H1 O1 M0 Q1 G0 Q0 H0 F1 F1 F0 B0 I1 I1 I1 I1 I0 J0 K0 L0 L1'); c.end('F', '-2', [w('001')], [w('1111010'), ('110', 'k+1')], '6*k+42')
        c = begin('3*k+6'); c.seq('E0 P1 A1 H1'); c.block('O1 M1 N1', 'k+1'); c.seq('O0'); c.end('Z', '3*k+8', [w('1'), ('101', 'k'), w('10101001')], [], '3*k+8')
    rb = '1111101110' if n == 16 else '11110111111010'
    h, seq = sim(n, '', 'A', '', ('F', tape('001', rb)), 200)
    assert (h, len(seq)) == ((-6, 172) if n == 16 else (-11, 135))


def main():
    if not __debug__:
        raise RuntimeError('enable assertions (do not pass -O)')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--champions', type=Path, required=True)
    parser.add_argument('--pred-dir', type=Path, required=True, help='directory containing pinned BB16_J16_w2.v and BB17_J17_w2_champ.v')
    args = parser.parse_args()
    configure(args.champions, args.pred_dir)
    for n in [16, 17]:
        core(n)
        endcaps(n)
        print(n, 'boot, literal and universal word checks passed')


if __name__ == '__main__':
    main()
