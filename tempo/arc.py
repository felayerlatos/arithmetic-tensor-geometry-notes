"""Closed-form budget calculator for the two cuts of the Gust table.
Only exponent arithmetic; no 16**k input is allocated. All logs are base 2.
R and S are logarithms of the respective rank ceilings, not total rank.
"""
from math import log2,sqrt,cos,sin,asin,acos,hypot,log,exp
from fractions import Fraction as Q
import argparse
if not __debug__:raise RuntimeError("Use without -O")

def rectangle(a,b,r,s):
    """Largest exact exponent of true hits at subexponential precision loss."""
    assert min(a,b,r,s)>=0
    x=min(a,b);z=hypot(r,s)
    if z>2*x:z=x+sqrt((z*z)/2-x*x)
    return min(a+b,max(r,s,z))

def direct(L,r,s):
    """Log of an upper bound on precision times recall. Can use unequal widths."""
    assert L>0 and min(r,s)>=0
    if hypot(r,s)>=L:return 0.
    a,b=acos(r/L),asin(s/L)
    t=(a+b)/2
    # stable form of 1-cos((a-b)/2)
    return min(0.,1-L*(2*sin((a-b)/4)**2)/(cos(t)+sin(t)))
def pooled(k,r,s,p):
    """Log of upper bound on recall at a lower bound p>0 on precision."""
    assert k>=1 and 0<p<=1 and min(r,s)>=0
    # Fixed lower bound on 1-exp(-1), as in BasinExample.lean.
    f=5/8;A=1/p-1
    # The tangent proof shares a slope for equal budgets. With unequal
    # budgets use the large low-error bucket instead (factor 4, not 2).
    c=2 if r==s else 4
    C=log2(2*(f+c*A)/f**2)
    # At a successful upper endpoint, keep the same placement and
    # relative hubs on all larger rectangles.
    hi=2*k;lo=hypot(r,s)
    if hi<=lo:return 0.
    for _ in range(64):
        v=(hi+lo)/2
        if direct(v,r,s)>1-C:lo=v
        else:hi=v
    if r==s:
        exact=min(2*k,sqrt(2)*(r+2*C)+2*sqrt(C*(r+C)))
        assert abs(hi-exact)<1e-8*max(1,exact)
    return min(0.,hi+log2(c)+log2(k+1)-2*k)
def check():
    assert abs(rectangle(1,1,1,1)-sqrt(2))<1e-12
    assert abs(rectangle(1,2,2,sqrt(6))-3)<1e-12
    assert abs(rectangle(1,2,3,0)-3)<1e-12
    assert 3e-15>2**direct(2048,1024,1024)>2e-15
    # The k=1024 numerical corollary uses these rational comparisons.
    assert Q(336,25)**4<2**15
    assert Q(1414214,10**6)**2>2
    assert Q(92803556,10**8)**2>Q(86125,10**5)
    assert Q(508865,10**7)*Q(1414214,10**6)+Q(92803556,10**8)<1
    assert Q(508865,10**7)*Q(31659,20)-Q(384,5)>Q(15,4)
    assert 2050**20<2**221 and pooled(1024,1024,1024,0.5)<-454
    for k in (64,128,256,512,1024):
        print(k,*[round(-pooled(k,k,k,p),3)for p in (1,.5,.1)])
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("k",type=int,nargs="?")
    ap.add_argument("--cuts",type=float,nargs=2)
    ap.add_argument("--precision",type=float,default=0.5)
    x=ap.parse_args()
    if x.k is None:check()
    else:
        k=x.k;r,s=x.cuts or (k,k)
        print("R,S",r,s,"True rows log2",2*k)
        print("asymptotic TP exponent/k (fixed ratios)",rectangle(1,1,r/k,s/k))
        print("finite log2 bound, precision x recall",direct(2*k,r,s))
        print("finite log2 bound, recall at precision >=",x.precision,pooled(k,r,s,x.precision))
