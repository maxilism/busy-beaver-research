"""Finite witnesses for the block comparison. See NOTE.md for the lifting proof."""
import re
from string import ascii_uppercase

states = ascii_uppercase[:20]
ref = '1RB0RB_1LC1RA_1LD1RE_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RA_1LP1LH_0LQ0LP_1RR0RS_0RN1RF_1RO1LM_0RD1RO_1RT1RN_1LT1RN_0LL0RB'
raw = '1RB0RB_1LC1RA_0RD1RE_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RA_1LP1LH_0LQ0LP_1RS0RS_0RN1RF_1RO1LM_0RD1RO_0LA1RT_1LT1RN_0LL1RR'
new = '1RB0RB_1LC1RA_0RQ1RD_0LF0LE_0LS1LD_1LG0LG_1LH1LF_1RI1LS_0RM1RJ_0RL1RK_1LI0RA_1RZ0RM_1RN0RN_1LO1RM_0LG1RP_0LA1RO_0RJ1LR_1LQ0LQ_0LT0LH_0RQ1RI'


def decode(code):
    rows = code.split('_')
    assert len(rows) == 20
    tm = {}
    for q, row in zip(states, rows):
        assert re.fullmatch(r'([01][LR][A-TZ]){2}', row)
        for b in range(2):
            w, d, r = row[3*b:3*b+3]
            tm[q,b] = int(w), {'L':-1, 'R':1}[d], r
    return tm


def step(tm, q, h, ones):
    w, d, r = tm[q,int(h in ones)]
    (ones.add if w else ones.discard)(h)
    return r, h+d


def boot(tm, count):
    q, h, ones = 'A', 0, set()
    seen = []
    for _ in range(count):
        if q not in seen:
            seen.append(q)
        q, h = step(tm, q, h, ones)
    return q, h, ones, ''.join(seen)


side = {q:int(q in 'DELM') for q in 'ADEFLMNT'}
symbol = '.0#1'

def exitrow(tm, q, c):
    v = symbol.index(c)
    ones = {i for i in (0,1) if (v >> (1-i)) & 1}
    h = side[q]
    for t in range(1,33):
        q, h = step(tm, q, h, ones)
        if q == 'Z' or h not in (0,1):
            return symbol[2*(0 in ones)+(1 in ones)], h, q, t
    raise AssertionError('32-step block bound exceeded')


def boots_and_labels():
    r, a, b = map(decode, (ref,raw,new))
    assert {k for k in r if r[k] != a[k]} == {('C',0),('N',0),('R',0),('R',1),('T',1)}
    x, y, z = boot(r,1545), boot(a,1637), boot(b,1637)
    order = y[3]
    assert len(order) == 20 and set(order) == set(states) and z[3] == states
    rename = dict(zip(order+'Z', states+'Z'))
    assert rename['A'] == 'A'
    for q in states:
        for bit in (0,1):
            w,d,s = a[q,bit]
            assert b[rename[q],bit] == (w,d,rename[s])
    word = '11111010010010010010'
    height = 0
    for c in word:
        height += 1 if c == '1' else -1
        assert height >= 0
    assert height == 0
    tape = {-12+2*i+k for i,c in enumerate('.'+word+'.##') for k in (0,1)
            if symbol.index(c) >> (1-k) & 1}
    assert x[:3] == y[:3] == ('M',-11,tape)
    assert z[:3] == (rename['M'],-11,tape) and rename['M'] == 'S'
    print('Boots: 1545 and 1637, head -11, ones',len(tape),'raw discovery order',order)


# Independent targets for every reference exit. Signs give the landing side
# in the neighboring block, not the direction of the next instruction.
target = {
 'A':'#<E5 1>A2 1<D3 0>A2', 'D':'.>F1 1<D2 #>F1 0<D2',
 'E':'#<L2 .<M2 .<L2 #<E2', 'F':'0>Z2 .>N2 1>K4 #>A2',
 'L':'1>F3 1<L2 1<M2 0<L2', 'M':'.>F3 #>N3 #>N3 #<M2',
 'N':'1>T2 1>N2 0<L3 0>N2', 'T':'.<L1 0<L1 1<D3 0>A2'}
gain = {('A','#'):2, ('N','.'):2, ('T','#'):4}


def check_rows():
    for q in side:
        for i,c in enumerate(symbol):
            w,e,s,n = target[q].split()[i]
            h,dt = {'<':-1,'>':2}[e],int(n)
            assert exitrow(decode(ref),q,c) == (w,h,s,dt)
            ans = ('1',2,'T',2) if (q,c)==('T','1') else (w,h,s,dt+gain.get((q,c),0))
            assert exitrow(decode(raw),q,c) == ans
            if s in side:
                assert side[s] == h%2
            else:
                assert (q,c,s) in [('F','.','Z'),('F','#','K')]
            print(q+c, (w,h,s,dt), ans)


def check_patterns():
    # Each nonliteral token is ANY word over its indicated alphabet. Thus u
    # can have arbitrary binary content, and v denotes the complement of u.
    # b is a run of zeros, d the corresponding ones, g the resulting hashes.
    # A sweep may cross a token only if every letter goes straight through in
    # the same state. The zero-length instance is an empty sweep.
    alph = {'u':'01','v':'10','b':'0','d':'1','g':'#'}
    pairs = {'u':'v','v':'u','b':'d','d':'b'}
    def pattern(start,q,h,finish,s,pos):
        a = list(start)
        for i in range(40):
            if i and (q,h) == (s,pos) and ''.join(a) == finish:
                return
            assert 0 <= h < len(a) and q in side, (a,q,h)
            token = a[h]
            if token in alph:
                out = 'g' if (q,token)==('E','d') else pairs[token]
                dirs = set()
                for c,want in zip(alph[token],alph[out],strict=True):
                    w,e,r,_ = target[q].split()[symbol.index(c)]
                    assert (q,c) not in [('F','#'),('T','0'),('T','1')]
                    assert (w,r) == (want,q)
                    dirs.add(e)
                assert len(dirs) == 1
                e, = dirs
                assert e == ('<' if side[q] else '>')
                a[h] = out
            else:
                assert (q,token) not in [('F','#'),('T','0'),('T','1')]
                w,e,q,_ = target[q].split()[symbol.index(token)]
                a[h] = w
            h += 1 if e == '>' else -1
        raise AssertionError(('pattern did not close',start,finish))

    pattern('.', 'M',0, '.', 'F',1)
    pattern('1','M',0,'#','M',-1)
    for a in '0#':
        pattern(a+'u#','M',0,'1u0','M',-1)
        pattern(a+'u..','M',0,'1u0.','M',-1)
        pattern(a+'u.#','M',0,'#u01','F',1)
    pattern('1u#','F',0,'#u1','F',1)
    pattern('0u#','F',0,'1u0','F',1)
    pattern('0u..','F',0,'1u0.','F',1)
    pattern('1u1b.','F',0,'#v.g#','M',1)
    pattern('.10.','F',1,'10##','Z',2)
    pattern('#110.','F',2,'10.##','M',-1)
    pattern('.','F',0,'0','Z',1)
    print('Symbolic word sweeps and all phase identities checked')


def test_small_return():
    # Test the clock accounting separately on a small, complete Return run.
    cells = '.110100.##'
    initial = {2*i+k for i,c in enumerate(cells) for k in (0,1)
               if symbol.index(c) >> (1-k) & 1}
    ends = []
    for code in (ref,raw,new):
        tm = decode(code)
        ones, q, h = initial.copy(), ('S' if code == new else 'M'), 1
        for t in range(1,50001):
            q,h = step(tm,q,h,ones)
            if q == 'Z':
                ends.append((t,h,ones))
                break
        else:
            raise AssertionError('small sample did not halt')
    tape = dict(enumerate(cells))
    q,i,n,extra = 'M',0,0,0
    for _ in range(50000):
        c = tape.get(i,'.')
        w,e,q1,dt = target[q].split()[symbol.index(c)]
        assert (q,c) not in [('F','#'),('T','0'),('T','1')]
        extra += gain.get((q,c),0)
        n += int(dt)
        tape[i] = w
        i += 1 if e == '>' else -1
        q = q1
        if q == 'Z':
            break
    assert q == 'Z'
    final = {2*j+k for j,c in tape.items() for k in (0,1)
             if symbol.index(c) >> (1-k) & 1}
    assert ends == [(n,2*i,final),(n+extra,2*i,final),(n+extra,2*i,final)]
    print('Small Return run:',n,'versus',n+extra,'through the final move')


def probe():
    # One unrestricted entry where the two step-for-step exits disagree.
    for m in (ref,raw):
        t = {0,1}
        q,h,n = 'T',0,0
        while q != 'Z' and n < 100:
            q,h = step(decode(m),q,h,t)
            n += 1
        if m == ref:
            assert (q,h,n,t) == ('Z',2,14,{1,2})
        else:
            assert q != 'Z' and n == 100
    print('T on isolated 11: reference halts in 14, candidate live through 100')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    boots_and_labels()
    check_rows()
    check_patterns()
    test_small_return()
    probe()
