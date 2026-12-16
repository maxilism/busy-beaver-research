"""Symbolic clock specification on naturals. Do NOT try to expand the blank values."""
if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')

def repeat(f,count,z):
    total=0
    for _ in range(count):
        z,c=f(z); total+=c
    return z,total

def inner(m,x):
    local=2*x+9+m*(2*x+12)
    if m==0:return x+4,local
    z,c=repeat(lambda v:inner(m-1,v),x+2,2)
    return z,c+local

def chain(f,n,z):
    total=0
    for m in range(n):
        z,c=f(m,z); total+=c
    return z,total

def outer(m,a):
    if m:
        z,c=repeat(lambda v:outer(m-1,v),a+1,5)
        return z,c+2*a+31+m*(2*a+10)
    k,r=divmod(a,3); assert r==2
    x,c=chain(inner,k+1,3)
    return x+2*(k+1)+2,c+2*a+6*k+21+2*x+10+(k+1)*(2*x+12)

def exitcost(a,n): return 2*a+6+n*(2*a+10)

def blank(rank):
    assert rank in (16,17)
    x,u=repeat(lambda v:outer(0,v),45,5)
    n=3 if rank==16 else 5
    k,r=divmod(x+2*n+2,3); assert r==rank-15
    a,v=chain(outer,k,5); last=k+(rank==16)
    B=a+2*last+2; assert B%3==0
    return ((1087 if rank==16 else 1214)+u+exitcost(x,n)+6*k+31+
            v+exitcost(a,last)+B+2)
