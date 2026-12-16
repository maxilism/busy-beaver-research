if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from collections import Counter
from machines import machine

class Run:
    def __init__(self,m,q='A',x=0,ones=()):
        self.m,self.q,self.x,self.ones,self.t=m,q,x,set(ones),0
    def step(self):
        x,p=self.x,self.ones
        w,d,q=self.m[self.q,x in p] # undefined on Z, never pads
        if w: p.add(x)
        else: p.discard(x)
        self.x,self.q,self.t=x+d,q,self.t+1
    def config(self): return self.q,self.x,self.ones

def block(m,q,ab):
    sides={'A':0,'D':1,'E':1,'F':0,'L':1,'M':1,'N':0,'T':0}
    r=Run(m,q,sides[q],[i for i in (0,1) if ab & (2>>i)])
    while r.q!='Z' and 0<=r.x<=1:
        assert r.t<40
        r.step()
    w=sum(2>>i for i in r.ones)
    return (r.q,r.x,w),r.t

def table20():
    both=[machine(20,v) for v in (False,True)]
    rows={}
    for q in 'ADEFLMNT':
        for b in range(4):
            u,v=[block(m,q,b) for m in both]
            rows[q,b]=(u,v)
            print('pair',q,format(b,'02b'),u,v)
    return rows

def visits(n,limits):
    a,b=Run(machine(n)),Run(machine(n,True))
    gains=Counter()
    while a.t<max(limits):
        # Lockstep on segments. The branch depends only on the reference.
        q,x=a.q,a.x
        k=q+str(int(x in a.ones))
        if n==19:
            seg={'F1':(1,3),'G0':(1,5),'O0':(6,14),'N0':(1,3),'S1':(1,5)}.get(k,(1,1))
            checks={'F1':(1,'1'),'G0':(-1,'000'),'O0':(-4,'01100'),'N0':(-1,'10'),'S1':(-1,'11')}
            if k in checks:
                off,s=checks[k]
                assert all((x+off+i in a.ones)==int(c) for i,c in enumerate(s)), (a.t,k,x,sorted(a.ones))
        elif n==21:
            seg=(2,4) if k=='H1' else (1,1)
            if k=='H1': assert x+1 in a.ones
        if seg!=(1,1): gains[k]+=1
        for _ in range(seg[0]): a.step()
        for _ in range(seg[1]): b.step()
        assert a.config()==b.config(),(a.t,b.t,k)
        if a.t in limits:
            display(a,b,gains)
            assert b.t==limits[a.t] or limits[a.t] is None
    assert a.t==max(limits)

def display(a,b,gains):
    print('checkpoint',a.t,b.t,'state',a.q,'head',a.x,'ones',len(a.ones),'support',sorted(a.ones) if len(a.ones)<100 else (min(a.ones),max(a.ones)),'detours',dict(gains))

if __name__=='__main__':
    visits(19,{204:226,1_000_000:None})
    table20()
    a,b=Run(machine(20)),Run(machine(20,True))
    for t,r in [(1545,a),(1637,b)]:
        for _ in range(t): r.step()
    assert a.config()==b.config()
    display(a,b,{})
    visits(21,{681:697,1_000_000:1_001_854})
