"""Pairwise cost for a common bit on integer board cells (Python 3.13, stdlib).

python site_cost.py a3 a5 b4 c3 c4 c5
python site_cost.py --check

Prices assume the single graph, Euclidean wire length and local linear
restrictions described in BOUNDARY.md. Input is the set of *outputs*
that must share a label, not an arbitrary list of squares in a move.
Distances are carried as integer sums of square roots. Divide the reported
walks by 2. Float values are for display only, never used for comparisons.
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache, total_ordering
from itertools import combinations, product
from math import isqrt, sqrt
import json
import re

@total_ordering
@dataclass(frozen=True)
class Length:
    terms: tuple = ()

    def __add__(self,other):
        t=dict(self.terms)
        for q,c in other.terms:
            t[q]=t.get(q,0)+c
        return Length(tuple(sorted((q,c) for q,c in t.items() if c)))

    def __sub__(self,other):
        return self+Length(tuple((q,-c) for q,c in other.terms))

    def __lt__(self,other):
        delta=(self-other).terms
        if not delta:return False
        # Rational enclosing intervals, including the signs of coefficients.
        # Refuse rather than guess in the event of an unresolved comparison.
        for bits in (10,20,40,80,160,320,640,1280,2560,5120):
            lo=hi=0
            for q,c in delta:
                u=isqrt(q << (2*bits))
                a=c*u
                b=a if q==1 else c*(u+1)
                lo+=min(a,b)
                hi+=max(a,b)
            if lo>0:return False
            if hi<0:return True
        raise ArithmeticError("unresolved radical comparison")

    def scale(self,n):
        return Length(tuple((q,c*n) for q,c in self.terms if c*n))

    def __str__(self):
        def term(q,c):
            prefix='-' if c<0 else '+'
            if q==1:return prefix+str(abs(c))
            coef='' if abs(c)==1 else str(abs(c))+'*'
            return prefix+coef+'sqrt('+str(q)+')'
        return ''.join(term(*p) for p in self.terms).lstrip('+') or '0'

    def number(self):
        return sum(c*sqrt(q) for q,c in self.terms)

ZERO=Length()

@lru_cache(None)
def root(n):
    if n==0:return ZERO
    m=1
    i=2
    while i*i<=n:
        while n%(i*i)==0:
            n//=i*i
            m*=i
        i+=1
    return Length(((n,m),))

@lru_cache(4096)
def dist(a,b):
    return root((a[0]-b[0])**2+(a[1]-b[1])**2)

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def boundary(points):
    pts=sorted(set(points))
    if len(pts)<3 or all(cross(pts[0],pts[-1],p)==0 for p in pts):
        return pts
    def chain(seq):
        stack=[]
        for p in seq:
            # Keep all collinear boundary terminals, not just the extreme points.
            while len(stack)>1 and cross(stack[-2],stack[-1],p)<0:stack.pop()
            stack.append(p)
        return stack[:-1]
    return chain(pts)+chain(reversed(pts))

def walk(order):
    return sum((dist(q,order[i-1]) for i,q in enumerate(order)),ZERO)

def insert(order,z):
    fee,i=min((dist(order[i-1],z)+dist(z,x)-dist(order[i-1],x),i)
              for i,x in enumerate(order))
    return fee,order[:i]+[z]+order[i:]

def quote(points):
    S=set(points)
    rim=boundary(S)
    inner=sorted(S-set(rim))
    hull=walk(rim)
    extras=[insert(rim,z)[0] for z in inner]
    lower=hull+max(extras,default=ZERO)
    route=rim
    for z in inner:
        _,route=insert(route,z)
    upper=walk(route)
    assert lower<=upper and set(route)==S and len(route)==len(S)
    assert len(inner)>1 or lower==upper
    return rim,inner,hull,lower,upper,route

def square(p):
    a=re.fullmatch(r"([A-Za-z])([1-9]\d{0,3})",p)
    if not a:raise ValueError("Use a1 through z9999")
    return ord(a[1].lower())-97,int(a[2])-1

def name(x):
    return chr(x[0]+97)+str(x[1]+1)

@lru_cache(4096)
def unpaid(hull,price,copies):
    """Smallest m with (copies-m)*price <= copies*hull, exact radicals.
    A diagram with length <= copies*hull has some cut of at most copies-m
    bits, so a sum representing the diagonal needs at least 2^m terms.
    Both arguments are twice the respective single-bit prices."""
    if copies<1:raise ValueError("Choose a positive number of copies")
    if price<=hull:return 0
    budget=hull.scale(copies)
    lo,hi=0,copies
    while lo<hi:
        mid=(lo+hi)//2
        if price.scale(copies-mid)<=budget:hi=mid
        else:lo=mid+1
    return lo

def report(coords,copies=100):
    rim,inner,hull,lo,hi,route=quote(map(square,coords))
    fee=unpaid(hull,lo,copies)
    def val(x):return {'exact':'('+str(x)+')/2','decimal':round(x.number()/2,10)}
    return dict(boundary=list(map(name,rim)),inside=list(map(name,inner)),
        hull_price=val(hull),pairwise_lower=val(lo),pairwise_upper=val(hi),
        exact=lo==hi,cycle=list(map(name,route)),
        summands=dict(copies=copies,per_graph_cap=val(hull.scale(copies)),
            min_count_lower_bound=2**fee if fee<512 else '2^'+str(fee),
            min_bits_lower_bound=fee),
        basis='one common bit per copy, asymptotic')

def shortest(points):
    """Independent tiny tour check. Does not assume boundary order or optimal insertion."""
    if not points:return ZERO
    @lru_cache(None)
    def rec(i,rest):
        if not rest:return dist(points[i],points[0])
        return min(dist(points[i],points[j])+rec(j,rest-{j}) for j in rest)
    return rec(0,frozenset(range(1,len(points))))

def segments(a,c,b,d):
    def sign(x,y,p):return cross(x,y,p)
    for k in (0,1):
        if min(a[k],c[k])>max(b[k],d[k]) or min(b[k],d[k])>max(a[k],c[k]):return False
    return sign(a,c,b)*sign(a,c,d)<=0 and sign(b,d,a)*sign(b,d,c)<=0

def check_guards(rim,inner):
    """The explicit crossing hypotheses from Insertion.lean, plus the
    clipped-distance inequalities used to pay each adjacent split."""
    if not inner:return
    z,=inner
    fee,_=insert(rim,z)
    assert fee>ZERO
    def DD(x,y):
        return min(dist(x,y),dist(x,z)+dist(z,y)-fee)
    for i,j in combinations(range(len(rim)),2):
        a,b,c,d=rim[i-1],rim[i],rim[j-1],rim[j]
        assert segments(a,c,b,d)
        assert segments(a,c,b,z) or segments(a,c,d,z)
        assert segments(b,d,a,z) or segments(b,d,c,z)
        assert DD(a,b)==dist(a,b) and DD(c,d)==dist(c,d)
        assert DD(a,c)+DD(b,d)>=DD(a,d)+DD(b,c)

def check():
    samples=list(product(range(-1,2),repeat=2))
    cases=Counter()
    for mask in range(512):
        pts=[p for j,p in enumerate(samples) if mask & (1<<j)]
        rim,inner,hull,lo,hi,route=quote(pts)
        assert len(inner)<=1 and (not inner or inner==[(0,0)])
        check_guards(rim,inner)
        assert lo==hi==shortest(pts)
        cases[str(lo-hull)]+=1
    print('3x3 all 512 marked subsets: crossing checks and independent shortest tours agree.')
    print('Twice the excess over hull:',dict(sorted(cases.items())))
    assert cases['0']==381 and sum(cases.values())==512
    print('Subset cost test uses geometric sites, not 512 claims of legal chess moves.')
    for cells in ('a3 a4 a5 c3 c5','a3 a5 b4 c3 c4 c5','a3 a4 a5 b3 b4 b5 c3 c4 c5',
                  'd4 e4 e5 d5 h6'):
        print(cells,report(cells.split())['pairwise_lower'])

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    p=ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--copies',type=int,default=100,help='copies for the separate sum-of-graphs bound')
    p.add_argument('cells',nargs='*')
    a=p.parse_args()
    if a.check:check()
    if a.cells:print(json.dumps(report(a.cells,a.copies),indent=2))
    elif not a.check:p.print_help()
