"""Replay the finite premises in NOTE.md. Original checks by maxilism, CC BY 4.0."""

STATES = 'ABCDEFGHIJKLMNOPQRS'
REF = '1LB0LM_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1LE_1RH1RI_0RH0RC_0RJ1RH_1RZ0RK_1LS1RL_1RK1RJ_1LA1LM_0LA0RO_0LC1RP_0LA1RN_0LR1LA_0RI1LR_0LS0LA'
ALT = '1LB0LM_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1RE_1RQ1RI_0RH0RC_0RJ1RH_1RZ0RK_1LS1RL_1RK1RJ_1LA1LM_0LO0RO_0LQ1RP_0LA1RN_0LR1LA_0RI1LR_0LS0LB'
MIRROR = '1RB0RS_1LC1LP_1LD1LC_0RE1LH_1RF1RE_0RG1LE_1LH1LJ_0RI1RA_0LJ1RI_0LL1LK_0LK0LC_1LZ0LM_1RO1LN_1LM1LL_0RO0RB_0RQ0LQ_0RH1LR_0RA1LP_1RA1RS'


def parse(s):
    rows = s.split('_')
    assert len(rows) == len(STATES)
    t = {}
    for q,row in zip(STATES,rows):
        assert len(row) == 6
        for a in range(2):
            w,d,p = row[3*a:3*a+3]
            assert w in '01' and d in 'LR' and p in STATES+'Z'
            t[q,a] = int(w),d,p
    return t


ref,alt,mir = map(parse,(REF,ALT,MIRROR))
slots = {('F',1),('G',0),('N',0),('O',0),('S',1)}


def check_tables():
    assert ref.keys() == alt.keys()
    assert {s for s in ref if alt[s] != ref[s]} == slots
    assert [s for s in ref if ref[s][2]=='Z'] == [('J',0)]
    # Recover the forced isomorphism on the directed labeled graphs.
    iso = {'A':'A', 'Z':'Z'}
    for _ in STATES:
        for (q,b),(w,d,p) in alt.items():
            if q in iso:
                u,e,v = mir[iso[q],b]
                assert u == w and e != d
                assert iso.setdefault(p,v) == v
    assert set(iso) == set(iso.values()) == set(STATES+'Z')
    print('Mirror relabeling A..S:', ''.join(iso[q] for q in STATES))


# Low bit is always the bit nearest the head. A context has four bits
# on each side. Vocabulary i contains length-five words on side i.
# Side 0 is left and side 1 is right.
BITS = range(2)

def images(c, vocab):
    q,l,a,r = c
    w,d,p = ref[q,a]
    i = int(d=='L')              # pushed side
    near = (l,r)
    gram = 2*near[i]+w           # newly exposed five-gram there
    pop = near[1-i]
    out = []
    for b in BITS:                # literally both choices for unknown cell
        if pop + 16*b in vocab[1-i]:
            n = [None,None]
            n[i] = gram%16
            n[1-i] = pop//2 + 8*b
            out.append((p,n[0],pop%2,n[1]))
    return i,gram,out


def invariant():
    blank = ('A',0,0,0)
    contexts = {blank}
    vocab = [{0},{0}]
    for _ in range(512):
        nc = contexts.copy()
        nv = [v.copy() for v in vocab]
        for c in contexts:
            if c[0] != 'Z':      # only Z is terminal
                i,g,out = images(c,vocab)
                nv[i].add(g)
                nc.update(out)
        if nc == contexts and nv == vocab:
            break
        contexts,vocab = nc,nv
    else:
        raise RuntimeError('no closure within cap')
    assert blank in contexts and all(0 in v for v in vocab)
    # Check the closed sets directly by sliding the observation window
    # on a concrete ten-cell string. Here indexing runs left to right.
    for q,l,a,r in contexts:
        if q == 'Z': continue
        w,d,p = ref[q,a]
        left = format(l,'04b')
        right = format(r,'04b')[::-1]
        for b in '01':
            if d == 'R':
                word = left + str(w) + right + b
                assert int(word[:5],2) in vocab[0]
                permitted = int(word[5:][::-1],2) in vocab[1]
                h = 5
            else:
                word = b + left + str(w) + right
                assert int(word[5:][::-1],2) in vocab[1]
                permitted = int(word[:5],2) in vocab[0]
                h = 4
            if permitted:
                assert (p,int(word[h-4:h],2),int(word[h]),
                        int(word[h+1:h+5][::-1],2)) in contexts
        if (q,a)==('F',1): assert r%2 == 1
        if (q,a)==('G',0): assert l%2 == r%2 == 0
        if (q,a)==('N',0): assert l%2 == 1
        if (q,a)==('O',0): assert l == 6   # 0110 in physical order
        if (q,a)==('S',1): assert l%2 == 1
    print('Closed contexts:',len(contexts),'five-grams L/R:',*[len(v) for v in vocab])


def window(t,q,word,h,steps):
    cells = list(map(int,word))
    for _ in range(steps):
        assert q != 'Z' and 0 <= h < len(cells)
        w,d,q = t[q,cells[h]]
        cells[h] = w
        h += 1 if d=='R' else -1
    return q,''.join(map(str,cells)),h


def local():
    cases = [('F',x+'11',1,1,3,('E',x+'11',0)) for x in '01'] + [
        ('G','000',1,1,5,('H','010',2)),
        ('N','10',1,1,3,('A','10',0)),
        ('O','01100',4,6,14,('E','01110',0)),
        ('S','11',1,1,5,('A','10',0))]
    assert {(q,int(s[h])) for q,s,h,*_ in cases} == slots
    for q,s,h,m,n,end in cases:
        assert window(ref,q,s,h,m) == end == window(alt,q,s,h,n)
        assert n >= m and end[0] != 'Z'
    print('All guarded blocks agree on state, head and every cell.')


def boot(t,steps):
    ones = set()
    h,q = 0,'A'
    for _ in range(steps):
        assert q != 'Z'
        w,d,q = t[q,int(h in ones)]
        if w: ones.add(h)
        else: ones.discard(h)
        h += 1 if d=='R' else -1
    return q,h,ones


def main():
    if not __debug__: raise RuntimeError('assertions required')
    check_tables()
    invariant()
    local()
    q,h,ones = boot(ref,204)
    assert (q,h,ones) == boot(alt,226) and q == 'N'
    print('Common boot 204/226:',q,h,'ones at',sorted(ones))
    assert alt['P',0] == (0,'L','A')


if __name__ == '__main__': main()
