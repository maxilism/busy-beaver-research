if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from collections import Counter
from replay import Run,block
from machines import machine

def local(n,q,word,start,end,counts):
    # No unmentioned exterior cell can affect these rays. Test every read.
    answers=[]
    for m,t in zip([machine(n),machine(n,True)],counts):
        r=Run(m,q,start,[i for i,s in enumerate(word) if s=='1'])
        for _ in range(t):
            assert 0<=r.x<len(word) and r.q!='Z'
            r.step()
        answers.append(r.config())
    assert answers[0]==answers[1] and answers[0][:2]==end

for a in '01': local(19,'F',a+'11',1,('E',0),(1,3))
for q,word,x,end,t in [('G','000',1,('H',2),(1,5)),('N','10',1,('A',0),(1,3)),('O','01100',4,('E',0),(6,14)),('S','11',1,('A',0),(1,5))]:
    local(19,q,word,x,end,t)
local(21,'H','11',0,('F',2),(2,4))
for n,q,allowed in [(21,'H',{('E',0,1,-1)}),(19,'F',{('E',0,1,-1)}),(19,'N',{('B',1,1,1),('P',1,1,1)})]:
    assert {(p,s,w,d) for (p,s),(w,d,r) in machine(n).items() if r==q}==allowed

# Selection is exactly the domain in hzyhhzy's bb20/README.zh-CN.md §1.
# The whole 32-row output is audited separately. This set is a hypothesis
# about the *source algorithm*, not derived by testing a finite prefix.
domain={'M':'0123','N':'0123','L':'0123','D':'123','F':'013','A':'0123','T':'02','E':'123'}
sides={'A':0,'D':1,'E':1,'F':0,'L':1,'M':1,'N':0,'T':0}
m,m2=machine(20),machine(20,True)
a,b=Run(m),Run(m2)
for r,t in ((a,209),(b,231)):
    for _ in range(t):r.step()
assert a.config()==b.config() and a.q=='M' and a.x==3
assert a.ones=={-9,-8,-5,-4,-2,0,1,2,6,8}
hits=Counter(); lookup={}
for q,i in sides.items():
    for z in range(4):
        u,v=block(m,q,z),block(m2,q,z)
        lookup[q,z]=(u[1],v[1])
        if str(z) in domain[q]:
            assert u[0]==v[0] and u[1]<=v[1]
            nr,dx,val=u[0]
            assert nr=='Z' or sides[nr]==dx%2
            if nr=='Z':assert (q,z,dx,val,u[1],v[1])==('F',0,2,1,2,2)
        elif (q,z)==('T',3): assert u[0]!=v[0]
        elif (q,z)==('F',2): assert u[0]==v[0] and u[0][0]=='K' and 'K' not in sides
        else: assert u==v # every other dash, not just the three W13 skipped
while a.t<1_000_000:
    q,x,p=a.q,a.x,a.ones
    assert x%2==sides[q]
    y=x-x%2
    z=2*(y in p)+(y+1 in p)
    assert str(z) in domain[q],(a.t,q,z)
    hits[q,z]+=1
    c,d=lookup[q,z]
    for _ in range(c):a.step()
    for _ in range(d):b.step()
    assert a.config()==b.config()
    if a.t in (1545,186445): print('20 paired checkpoint',a.t,b.t,a.q,a.x,len(a.ones))
print('20 final prefix',a.t,b.t,a.q,a.x,len(a.ones),'observed ports',len(hits))
assert len(hits)<=27 and b.t-a.t>=92
