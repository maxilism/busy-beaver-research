#!/usr/bin/env python3
"""Plain Python 3. Deterministic whole-tape joins and all guarded local films.
Not an attempt to run the astronomical computation to completion. The induction and
termination source are in RESULT.md. A sparse set represents the entire infinite tape.
"""
if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')
from itertools import product
M='1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB'
R='1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LH1RZ_0LC1RB_0LE0LB'
S='1LH0LH_1LC1RA_1RE0LD_0RB0LG_0RF0RC_1LA1RZ_0LC1RB_0LB1RG'
U,V,K='01','11','011';D,T=U*4,V*2

def step(tab,conf,trace=None):
    q,h,a=conf; b=int(h in a); z=tab.split('_')[ord(q)-65][3*b:3*b+3]
    if trace is not None:trace.append(q+str(b))
    w,d,t=z;(a.add if w=='1' else a.discard)(h);return t,h+(1 if d=='R' else -1),a

def advance(tab,conf,n):
    tr=[]
    for _ in range(n):conf=step(tab,conf,tr)
    return conf,tr

def lowered(conf):
    q,h,a=conf;a=set(a)
    if q=='F':assert {h-1,h-2}<=a;a.remove(h-1)
    return q,h,a

def all_local():
    cases=0
    for bits in product(range(2),repeat=5):
        a={i for i,v in zip(range(-2,3),bits) if v}
        for q in 'ABCDEFG':
            if q=='A' and -1 not in a or q=='E' and -1 not in a or q=='F' and not {-2,-1}<=a:continue
            old=(q,0,set(a));out=step(M,(q,0,set(a)));f0=q=='F' and 0 not in a
            l,tr=advance(R,(q,0,set(a)),5 if f0 else 1);assert l==out and not any(t[0]=='Z' for t in tr)
            rr,tr=advance(S,lowered(old),5 if f0 else (3 if q=='A' else 1));target=lowered(out)
            if q=='F' and 0 in a:assert target[0]=='Z';target[2].remove(-1)
            assert rr==target and not any(t[0]=='Z' for t in tr),(q,bits,rr,target)
            # Closure of guards on the resulting *logical* single-step.
            s,j,t=out
            if s in 'AE':assert j-1 in t
            if s=='F':assert {j-2,j-1}<=t
            cases+=1
    print(f'{cases} guarded finite-context cases; all endpoints, costs, first-halt and guards agree.')

def canon(tab,old,mirror=False):
    labels=dict(zip(old,'ABCDEFGH'));labels['Z']='Z';chunks=tab.split('_');out=[]
    for q in old:
        s=chunks[ord(q)-65];v=''
        for w,d,r in (s[:3],s[3:]):v+=w+({'R':'L','L':'R'}[d] if mirror else d)+labels[r]
        out.append(v)
    return '_'.join(out)

def checkpoints():
    w0=V+U+D*2+T*56+V+K
    words=[w0,V+U+D+T+D*2+T*55+V+K]
    for name,tab,root,n,origin,times in [('published',R,'F',5,-3,[35243,45803]),('retimed',S,'E',4,-2,[44478,55870])]:
        conf,trace=advance(tab,(root,0,set()),n);assert conf==('B',origin,{origin+2,origin+3});print(name,'boot',trace,'=>',conf)
        for w,t,h0 in zip(words,times,[227,235]):
            conf,tr=advance(tab,conf,t-n);n=t;h=h0+(origin+3);full={h-len(w)+i for i,b in enumerate(w) if b=='1'};want=('F',h,full)
            assert conf==(lowered(want) if tab==S else want)
            print(name,'time',t,'F@',h,'ones',len(conf[2]),'exteriors checked')
    for tab in R,S:
        q,h,a='B',0,{2,3};trace=[]
        for _ in range(20):q,h,a=step(tab,(q,h,a),trace)
        print('after seed',('S' if tab==S else 'R'),','.join(trace))
    print('same retimed machine, blank A:',canon(S,'EBCDAFGH'));print('optional 1RB-start sibling, one move shorter:',canon(S,'FAHCDEGB',True))

if __name__=='__main__':all_local();checkpoints()
