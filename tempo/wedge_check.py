"""A white one-wall strategy certificate. Independent of the price solver.
The file is a collection of post-White positions. Every Black response
is re-generated. No dependency on any tablebase or on a C++ program.
"""
import sys
from collections import Counter
from itertools import product
from functools import cache
from pathlib import Path
from hashlib import sha256
if not __debug__:raise RuntimeError("assertions required")
DIR=Path(__file__).resolve().parent
ZERO=(0,0)
D=tuple(e for e in product(range(-1,2),repeat=2) if e!=ZERO)
def rad(p):return max(abs(p[0]),abs(p[1]))
def add(p,q):return p[0]+q[0],p[1]+q[1]
def sub(p,q):return p[0]-q[0],p[1]-q[1]
def segment(a,b,block):
    if a==b:return False
    x,y=sub(b,a)
    if x!=0 and y!=0 and abs(x)!=abs(y):return False
    i,j=sub(block,a)
    return i*y!=j*x or not (0<i*x+j*y<x*x+y*y)
def start(x,w,r):
    return (w!=r and r!=ZERO and rad(w)>=2 and x+w[0]>=0 and x+r[0]>=0
        and not segment(r,ZERO,w))
def zone(x,w,r):
    return (0<=x<=9 and x+w[0]>=0 and x+r[0]>=0 and 2<=rad(w)<=9 and
            r!=ZERO and abs(r[0])<=8 and abs(r[1])<=12 and w!=r)
@cache
def backward(w,r):
    """All usable pre-White offsets. At a distant rank (|y|=12) the queen
    can only stand still or move vertically back into the relative window.
    A reverse ray stops immediately before a king; far endpoint included
    on the same file only."""
    out=[]
    for e in D:
        v=add(w,e)
        if 2<=rad(v)<=9 and v!=r:out.append((v,r))
        if abs(r[1])==12:continue
        p=add(r,e)
        while abs(p[0])<=8 and abs(p[1])<=12 and p!=ZERO and p!=w:
            if abs(p[1])!=12 or e[0]==0:out.append((w,p))
            p=add(p,e)
    return tuple(out)
def successors(x,w,q,k):
    live=segment(q,ZERO,w)
    for e in D:
        if x+e[0]<0 or rad(sub(w,e))<=1 or segment(q,e,w):continue
        assert e!=q,('capture',x,w,q,e)
        live=True
        # x=9 encodes every x>=9. The charge +2*(B.x-x) is implicit.
        charts=[(min(9,x+e[0]),k-1-2*max(0,x+e[0]-9))]
        if x==9 and e[0]<0:charts.append((9,k+1))
        t=q[1]-e[1]
        ys={min(12,max(-12,t))}
        if abs(q[1])==12:ys.add(q[1])
        for (a,j),y in product(charts,ys):
            yield a,sub(w,e),(q[0]-e[0],y),j
    assert live,('stalemate',x,w,q)
def bonus(a):return 3 if a<4 else 0
def roots():
    for x in range(10):
        for t in range(1,13):
            for i in range(7):
                a=x+i
                if a<2:continue
                v=(i+1,-t)
                for z,y in product(range(-3,3),range(-1,max(1,8-t)+1)):
                    if y+t>=1:yield 'end',x,(z+i,y),v,2*a+2+bonus(a)
                for p,q in product(range(-2,3),range(-1,3)):
                    if q+t>=1:yield 'close',x,(p,q),v,2*a+3+bonus(a)
            for p,q,h in product(range(-3,4),range(-3,4),range(2,5)):
                if q+t>=1:yield 'relay',x,(p,q),(h,-t),2*x+14
def check(file='white0.txt'):
    raw=(DIR/file).read_bytes()
    cert={};admit={};stats=Counter()
    for row in raw.decode('ascii').splitlines():
        x,i,j,h,s,t=map(int,row.split())
        w=(i,j);r=(h,s)
        assert (x,w,r) not in cert
        assert zone(x,w,r) and 1<=t<=80,(x,w,r,t)
        cert[x,w,r]=t
        for v,p in backward(w,r):
            if not start(x,v,p):continue
            key=(x,v,p)
            if key not in admit or admit[key][0]>t:admit[key]=(t,w,r)
    def need(key,k):
        assert key in admit and admit[key][0]<=k,('missing',key,k,admit.get(key))
    for (x,w,r),t in cert.items():
        m=0
        for a,u,p,k in successors(x,w,r,t):
            assert zone(a,u,p) and start(a,u,p)
            need((a,u,p),k)
            m+=1
        stats['child charts']+=m
        stats['mate nodes']+=not m
    for name,x,w,r,h in roots():
        if start(x,w,r):
            need((x,w,r),h)
            stats[name]+=1
    print(f'wedge: actions={len(cert)} admitted={len(admit)} {dict(stats)} failed=0')
    print('white certificate sha256:',sha256(raw).hexdigest())
    return cert,admit
if __name__=='__main__':check(*sys.argv[1:])
