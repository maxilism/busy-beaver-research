"""A finite inductive invariant for the BB19 reference, checked after discovery."""
if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from collections import defaultdict,deque
from machines import machine

def prove():
    m=machine(19)
    # Each half stores four bits nearest first, with nearest in bit zero.
    # A tuple (left,q,current,right) is a possible centered window.
    start=(0,'A',0,0)
    centers={start}
    queue=deque([start])
    # edges[side][prefix] collects possible fifth bits on that side.
    edges=[defaultdict(set),defaultdict(set)]
    pending=[defaultdict(set),defaultdict(set)]
    for e in edges:e[0].add(0)
    def complete(side,s,far):
        l,q,c,r=s
        if side==0: l+=8*far
        else: r+=8*far
        s=(l,q,c,r)
        if s not in centers:
            centers.add(s); queue.append(s)
            assert len(centers)<=10240 # (19 + terminal) * 2^9
    while queue:
        l,q,c,r=queue.popleft()
        if q=='Z':continue
        w,d,nq=m[q,c]
        into=int(d<0)
        before,other=(l,r) if d>0 else (r,l)
        top=(2*before+w)%16
        far=before//8
        if far not in edges[into][top]:
            edges[into][top].add(far)
            for state in tuple(pending[into][top]):complete(into,state,far)
        partial=(top,nq,other%2,other//2) if d>0 else (other//2,nq,other%2,top)
        out=1-into
        pending[out][other].add(partial)
        for far in tuple(edges[out][other]):complete(out,partial,far)
    # From here on, the discovery algorithm is irrelevant. Check induction
    # premises directly over the frozen finite sets. No reachability filter.
    assert start in centers and all(0 in e[0] for e in edges)
    for l,q,c,r in centers:
        if q=='Z':continue
        if q=='F':assert r%2==1
        if q=='N':assert l%2==1
        if (q,c)==('G',0):assert l%2==r%2==0
        if (q,c)==('O',0):assert l==6 # 0,1,1,0 nearest first
        if (q,c)==('S',1):assert l%2==1
        w,d,nq=m[q,c]
        if d==1:
            v=(2*l+w)%16
            assert l//8 in edges[0][v]
            for far in edges[1][r]: assert (v,nq,r%2,r//2+8*far) in centers
        else:
            v=(2*r+w)%16
            assert r//8 in edges[1][v]
            for far in edges[0][l]: assert (l//2+8*far,nq,l%2,v) in centers
    print('BB19 closed centers and side edges',len(centers),*[sum(map(len,e.values())) for e in edges])

if __name__=='__main__':prove()
