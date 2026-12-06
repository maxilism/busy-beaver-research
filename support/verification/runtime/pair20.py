"""Pair-clock comparison. Original work by maxilism. CC BY 4.0.
The full-run domain and termination lemma is credited in pair20.md.
"""
from collections import Counter

REFERENCE='1RB0RB_1LC1RA_1LD1RE_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RA_1LP1LH_0LQ0LP_1RR0RS_0RN1RF_1RO1LM_0RD1RO_1RT1RN_1LT1RN_0LL0RB'
VARIANT='1RB0RB_1LC1RA_0RD1RE_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RA_1LP1LH_0LQ0LP_1RS0RS_0RN1RF_1RO1LM_0RD1RO_0LA1RT_1LT1RN_0LL1RR'
# Literal state, index within current pair, permitted pair values.
DOMAIN={'M':(1,'0123'),'N':(0,'0123'),'L':(1,'0123'),'D':(1,'123'),'F':(0,'013'),'A':(0,'0123'),'T':(0,'02'),'E':(1,'123')}
def parse(code):
 rows=code.split('_');assert len(rows)==20 and all(len(r)==6 for r in rows)
 return {(q,b):(int(r[3*b]),{'L':-1,'R':1}[r[3*b+1]],r[3*b+2]) for q,r in zip('ABCDEFGHIJKLMNOPQRST',rows) for b in (0,1)}
def exact(tm,n):
 q='A';h=0;ones=set()
 for _ in range(n):
  w,d,q=tm[q,int(h in ones)];(ones.add if w else ones.discard)(h);h+=d
 return q,h,ones
def block(tm,q,head,b):
 cells=[b//2,b%2];steps=0
 while 0<=head<2 and q!='Z':
  assert steps<20;w,d,q=tm[q,cells[head]];cells[head]=w;head+=d;steps+=1
 return (q,head,cells[0]*2+cells[1]),steps

def check():
 ref,alt=map(parse,(REFERENCE,VARIANT));c=exact(ref,209);assert c==exact(alt,231)==('M',3,{-9,-8,-5,-4,-2,0,1,2,6,8});assert exact(ref,1545)==exact(alt,1637)
 coef={}; transitions={}
 for q,(p,S) in DOMAIN.items():
  for b in map(int,S):
   end,t=block(ref,q,p,b);ee,u=block(alt,q,p,b);assert end==ee and u>=t
   if u>t:coef[q,b]=u-t
   qq,hh,_=end
   if qq=='Z':assert (q,b,hh)==('F',0,2)
   else:assert DOMAIN[qq][0]==hh%2 and hh in (-1,2)
   transitions[q,b]=end,t,u
 assert len(transitions)==27 and coef=={('N',0):2,('A',2):2,('T',2):4}
 # Concrete finite prefix, in the same absolute coordinates as both literal runs.
 q,h,ones=c;x,p=divmod(h,2);tape={x//2:2*int(2*(x//2) in ones)+int(2*(x//2)+1 in ones) for x in ones};t,u=209,231;visits=Counter()
 while t<1_000_000:
  b=tape.get(x,0);assert q!='Z' and DOMAIN[q][0]==p;entry=(q,b);visits[entry]+=1;(q,h,w),a,z=transitions[entry];tape[x]=w;t+=a;u+=z;x+=1 if h==2 else -1;p=h%2
 newones={2*i+j for i,w in tape.items() for j in range(2) if w & (2>>j)}
 assert (q,2*x+p,newones)==exact(ref,t)==exact(alt,u)
 assert u==t+22+sum(d*visits[key] for key,d in coef.items());print('27 writing/moving exits verified; 209/231 and 1545/1637 blank joins.')
 print('Binary replay at equal state, absolute head, and full tape:',t,u,'difference',u-t,'visits',[(key,visits[key]) for key in sorted(coef)])
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Run without -O.')
 check()
