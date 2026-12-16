"""Adjacent-column replay. No search, no engine, no writes. Python 3.13."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import contextlib, io, runpy, sys

assert __debug__, 'Do not use -O'
root=Path(__file__).resolve().parent
old=sys.argv
try:
    sys.argv=['recount.py','--n','42','--orbit',str(root/'input')]
    with contextlib.redirect_stdout(io.StringIO()):
        lib=runpy.run_path(str(root/'recount.py'))
finally:
    sys.argv=old

def guarantee(cols,t,sign):
    # ge_N - gt_0 - sum of positive parts (natural subtraction in Lean).
    ge=[sum(sign*(v-t)>=0 for v in col.values()) for col in cols]
    gt=[sum(sign*(v-t)>0 for v in col.values()) for col in cols]
    debt=sum(max(0,b-a) for a,b in zip(ge,gt[1:]))
    return max(0,ge[-1]-gt[0]-debt)

def bounds(cols,t):
    keys=set.intersection(*(set(col) for col in cols))
    lane=sum(cols[0][h]<=t<=cols[-1][h] and
             all(not(a[h]<t<b[h]) for a,b in zip(cols,cols[1:])) for h in keys)
    up=max(guarantee(cols,t,1),guarantee(cols[::-1],t,-1))
    either=max(up,guarantee(cols,t,-1),guarantee(cols[::-1],t,1))
    exact=sum(sum(v==t for v in col.values()) for col in cols)
    assert 0<=lane<=exact and 0<=up<=either<=exact
    return lane,up,either,exact

@cache
def best4miss(p,r):
    # p is sorted, multiplicities retained. Place each interval as far
    # right as the first covered item permits, or discard that item.
    @cache
    def solve(i,left):
        if i==len(p):return 0
        if left==0:return len(p)-i
        j=i+1
        while j<len(p) and p[j]<=p[i]+2*r:j+=1
        return min(1+solve(i+1,left),solve(j,left-1))
    return solve(0,4)

def audit(n):
    S=[s for s in product(range(n),repeat=2) if n in (36,42) or s[0]>=s[1] and 3*s[1]>=2*n]
    samples=[]
    probes=[]
    for B,t0 in lib['choices'][n]:
        W=lib['points'](n,B,t0)
        samples.append((B,W,len(probes)))
        probes.extend((*w,*s,*B) for s in S for _,_,w in W)
    q,p=lib['unpack'](n,probes)
    row_count=Counter()
    weight=Counter()
    cert=Counter()
    missed=[]
    witness=None
    for B,W,base in samples:
        levels=[sorted({k for i,k,w in W if i==b}) for b in range(5)]
        assert all(levels)
        assert len({w for _,_,w in W})==len(W)
        for si,s in enumerate(S):
            D={(b,k):{} for b in range(5) for k in levels[b]}
            targets=set()
            R=[{} for _ in range(5)]
            for z,(b,k,w) in enumerate(W,start=base+si*len(W)):
                if q[z]<=0:continue
                h=w[1] if b in (0,2) else w[0]
                assert h not in D[b,k]
                D[b,k][h]=q[z]
                R[b].setdefault(q[z],[]).append(p[z])
                targets.add(q[z])
            for t in sorted(targets):
                lo=[bounds([D[b,k] for k in levels[b]],t) for b in range(5)]
                d=tuple(min(vals) for vals in zip(*lo))
                assert d[3]==min(len(r.get(t,[])) for r in R)
                for key,val in enumerate(d):
                    row_count[key]+=val>0;weight[key]+=val
                if d[1]<d[3]:missed.append((B,s,t,d))
                if not d[3] or n==39:continue
                bins=[sorted(r[t]) for r in R]
                assert min(map(min,bins))>0
                gap=min(abs(x-y) for L,U in combinations(bins,2) for x in L for y in U)
                for r in (0,1):
                    if gap<=2*r:continue
                    opt=best4miss(tuple(sorted(sum(bins,[]))),r)
                    assert opt>=d[3]>=d[2]
                    cert[r,'rows']+=1
                    cert[r,'lower']+=d[2]
                    cert[r,'exact']+=opt
                    if not witness or (r,d[2],gap)>(witness[0],witness[1],witness[2]):
                        witness=(r,d[2],gap,B,s,t,bins)
    row=tuple(row_count[i] for i in range(4))
    mass=tuple(weight[i] for i in range(4))
    print(n,'rows',row,'mass',mass,'upward gaps',len(missed))
    if n==36:assert row==mass==(650,695,695,695)
    if n==39:assert row==(0,273,273,273) and mass==(0,546,546,546)
    if n==45:assert row==(480,529,529,529) and mass==(960,1489,1489,1489)
    if n==42:
        assert row==(1072,1798,1798,1798) and mass==(2098,3830,3833,3833)
        assert [(s,t,d[-1]-d[1]) for _,s,t,d in missed]==[((40,10),18,2),((41,10),18,1)]
        print('  gaps',missed)
    if n==42:
        assert (cert[0,'rows'],cert[0,'lower'],cert[0,'exact'],cert[1,'rows'])==(34,34,142,0)
    if n!=39:
        print('  strong separation (rows, lower, true best-4 misses on those rows):',
              [tuple(cert[r,x] for x in ('rows','lower','exact')) for r in (0,1)])
        print('  example (r,bound,gap,B,S,q,p):',witness)
    return row,mass

def toy():
    # Not chess. Every fixed lane has one parity. Each column has both.
    width=2
    length=21
    traces=[[{h:z+(z+h+i)%2 for h in range(width)} for z in range(length)]for i in range(5)]
    J=sum(max(0,v[h]-u[h]-1) for cols in traces for u,v in zip(cols,cols[1:]) for h in u)
    for t in range(1,length):
        assert min(guarantee(cols,t,1) for cols in traces)==width
        for h in range(width):
            assert not all(any(col[h]==t for col in cols) for cols in traces)
    print('toy, not chess: fixed-lane sum of excess jumps:',J,'column coverage:',width*(length-1))
    assert J==5*(length-1)

toy()
print('order: fixed transverse coordinate / upward / both directions / direct')
for n in (42,36,39,45):
    audit(n)

