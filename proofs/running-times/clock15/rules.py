"""Symbolic two-stack checks. A (w,n) token means an arbitrary n-fold power.
# is infinite zero; l and s denote opaque arbitrary streams. Nearest cell first.
"""
if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')
J='1LH0LG_0LI1RC_0LD1LA_0RE1LD_0RH1RL_1RB1RF_1LA1LG_1RF0RO_1LJ1LI_0LK1LI_1RL1RE_0RL0RF_0LA0RN_0LA1RO_1RZ1RM'
W='1LG1LA_0LI1RC_0LD1LG_0RK1LD_0RM1RL_1RB1RF_1LH0LA_1RF1LE_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1LM1RO_1RZ1RM'

def action(q,b):
    i=3*int(b);return J.split('_')[ord(q)-65][i:i+3]

def word(s):
    out=[]
    for part in s.split():
        if '^' in part:out.append(tuple(part.split('^')))
        else:out.extend(part)
    return out

def bit(t,b):
    u,*r=t
    if u=='#':assert b=='0';return t
    if isinstance(u,tuple):
        w,n=u;assert b==w[0];return [(w[1:]+b,n)]+bit(r,b)
    assert b==u;return r

def power(t,w,n):
    u,*r=t
    if isinstance(u,tuple):assert u==(w,n);return r
    assert u==w[0];return [u]+power(r,w[1:]+u,n)

def normal(t):
    t=list(t)
    for i in range(len(t)):
        if not isinstance(t[i],tuple):continue
        w,n=t[i]
        while i and t[i-1]==w[-1]:
            t[i]=t[i-1];i-=1;w=w[-1]+w[:-1];t[i]=(w,n)
    while len(t)>=2 and t[-2:]==['0','#']:del t[-2]
    return t

def check(name,start,prog,end):
    def parse(desc):
        l,q,r=desc.split('|');return [word(l),word(r)],q[0],int(q[1]=='>')
    t,q,k=parse(start)
    for block in prog.split():
        seq,_,n=block.partition('^');units=[seq[i:i+2] for i in range(0,len(seq),2)]
        inp=out='';side=k
        for v,b in units:
            assert q==v;w,d,q=action(q,b);inp+=b;out=w+out
            k=int(d=='R')
            if n:assert k==side
            else:t[side]=bit(t[side],b);t[1-k]=[w]+t[1-k];side=k
        if n:
            assert q==units[0][0];t[k]=power(t[k],inp,n);t[1-k]=[(out,n)]+t[1-k]
    u,p,h=parse(end);assert (q,k)==(p,h),(name,q,k,p,h)
    for a,b in zip(t,u):assert normal(a)==normal(b),(name,a,b,normal(a),normal(b))

# Each row is start, action word, end. The left/right words are near-first;
# the arrow selects which top is scanned. A direction change needs no offset fixup.
rows={
'pass':('1^y 01^j 0l|F>|010s','F0B1C0 D1D1 D1^y D0E1L1 F1^y','1^y 01 01^j 0l|F>|0s'),
'big':('1^y 01^j 0l|F>|011s','F0B1C1A1 G1 G1^y G0A1^j G0','l|A<|1 01^j 1 1^y 01s'),
'inner-end':('1^y 01^j 0#|F>|00s','F0B0 I1 I1^y I0J1^j I0J0K0L0L1','001#|F>|11^j 1^y 1 0s'),
'outer-end':('1^y 01^j 001#|F>|0#','F0B0 I1 I1^y I0J1^j I0J0K1E0H1','001#|O>|11^j 1^y 1#'),
'expand':('01#|A<|111 111^c 0s','A0H1 O1M1N1 O1M1N1^c O1M0A1 G1G0A1 G1G0A1^c G0A0','#|H<|110 110 110^c 0s'),
'reset':('01#|A<|101s','A0H1O1M1N0A0H1O1M0A1G0A0H0F1F1F0B0I1I1I1I1I0J0K0L0L1','001#|F>|111101s'),
'inner-enter':('#|H<|1^x 0s','H0 F1^x','1 1^x 0#|F>|0s'),
'outer-enter':('001#|F>|1^a 0s','F1^a','1^a 001#|F>|0s'),
'inner-turn':('#|A<|s','A0','#|H<|1s'),
'finish':('001#|O>|111^k #','O1M1N1^k O0','1 101^k 001#|Z>|#')}
if __name__=='__main__':
    for name,args in rows.items():check(name,*args)
    print(len(rows),'symbolic action rows verified')
