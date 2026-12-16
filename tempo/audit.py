"""Independent finite check: no chess solver, no producer code. Python 3.13."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from tempo import (load,norm,minus,plus,times,dot,ray,box,Z,DIRS,AXES,LONG,KINGS,QUEENS,
                   ZONES,canonical,transform,product,cache)
from collections import Counter,defaultdict
from hashlib import sha256

if not __debug__:raise RuntimeError("Assertions required.")
QOLD=QUEENS
WPOST=box(4,2)+LONG
FARQ=tuple((x,13)for x in range(-1,2))+tuple((13,x)for x in range(-1,2))+tuple(
    (13,j-13)for j in range(-2,3))+tuple((13,13-j)for j in range(-2,3))+((13,3),)
QPOST=box(4,1)+FARQ
LIVE=ZONES[2:]
def axis(w):return w[0]//5,w[1]//5
def frames():
    # Reps: a capped at 2, t at 6, l at 4. Map relative action to child charts.
    d=defaultdict(set)
    for a,t,l in product(range(3),range(7),range(5)):
        b=(a,a+t)
        n=1+2*(a+t)+l
        if n<3:continue
        g=min(1,a),min(4,t),min(2,l)
        for e in DIRS:
            m,j,f=canonical(n,plus(b,e))
            if m>=0:d[g,e].add((2*(a-m),j,f))
            assert (m>=0)==(a>0 or e[0]>=0 and (t>0 or e[1]>=0))
    return d
def wc(w,e):
    # Pairs (candidate tag, old directional reading after White minus new reading after Black).
    if w not in LONG:
        v=minus(w,e);t=norm(w)-norm(v)
        if norm(v)<=3:return ((v,t),)
        return tuple((times(a,5),t) for a in AXES if dot(a,v)==norm(v))
    a=axis(w);b=(-a[1],a[0]);i=dot(a,e)
    out=[(w,i)] # same coordinate >=4
    for h in range(3-i,4):
        out.extend((plus(times(a,h),times(b,j)),i) for j in range(-3,4))
        out.extend((times(b,s),h+i-4)for s in (-5,5))
    return tuple(out)
def white_budget(g,c):
    """Cost ceiling inferred in reverse from every possible predecessor.
    Ignore positions priced <=1 only on the edge with a close king.
    """
    B=defaultdict(lambda:99)
    def setmin(w,q,k):
        if (w,q) not in B or B[w,q]>k:B[w,q]=k
    for w in WPOST:
        kings=[]
        if w not in LONG:
            for e in DIRS:
                u=minus(w,e)
                if 2<=norm(u)<=3:kings.append((u,1+norm(w)-norm(u)))
        else:kings.append((w,0))
        for q in QPOST:
            if w==q:continue
            if w in KINGS:
                # White queen moves, including long rays and a distant or screened old origin.
                for r in QOLD:
                    debt=c[g,w,r]
                    if not g[0] and w not in LONG and norm(w)<=1+debt:continue
                    if r==Z or norm(q)>4 or ray(minus(q,r)):
                        setmin(w,q,debt+1)
            if ray(q):
                if norm(q)>=(5 if w in LONG else 3) and (g[0] or w in LONG):
                    # Old queen shielded by the white king. WK spent this move, pre-debt 5.
                    setmin(w,q,5 if w in LONG else 3+norm(w))
            else:
                r=q if norm(q)<4 else Z
                for u,k in kings:
                    debt=c[g,u,r]
                    if not g[0] and u not in LONG and norm(u)<=1+debt:continue
                    setmin(w,q,debt+k)
    return B
def audit(details=False,c=None):
    if c is None:c=load()
    nexts=frames();stats=Counter()
    # Symmetries fixing a chart: the program may choose one chart in a tie.
    mirrors=0
    for (g,u,r),debt in c.items():
        if g not in LIVE:continue
        a,t,l=g
        for flip in [(False,False,True)]*(t==0)+[(False,True,False)]*(l==0)+[(True,False,False)]*(l==t==0):
            f=(-1 if flip[0] else 1,-1 if flip[1] else 1,flip[2])
            assert debt==c[g,transform(f,u),transform(f,r)]
            mirrors+=1
    print('tie checks:',mirrors)
    selected={}
    for g in LIVE:
        @cache
        def child(e,u,s):
            return max(t+c[j,transform(f,u),transform(f,s)] for t,j,f in nexts[g,e])
        @cache
        def cost(e,w,s):
            return max(t+child(e,v,s) for v,t in wc(w,e))
        allowed=white_budget(g,c)
        for w in WPOST:
            for q in QPOST:
                h=allowed.get((w,q),99)
                if h==99:
                    stats['inactive']+=1
                    continue
                if norm(q)==1 and norm(minus(q,w))>=2:
                    stats['capture']+=1
                    continue
                steps=[]
                for e in DIRS:
                    if not nexts[g,e] or norm(minus(w,e))<2 or ray(minus(q,e)):continue
                    s=minus(q,e)
                    v=cost(e,w,s if norm(s)<=3 else Z)
                    steps.append((v,e))
                if not steps:
                    assert not ray(q) and norm(q)==2,(g,w,q,h)
                    stats['stalemate']+=1
                    continue
                price,e=min(steps)
                if price>h:raise AssertionError((g,w,q,h,steps))
                stats['step']+=1
                if price==h:stats['tight']+=1
                if details:selected[g,w,q]=(h,e,price)
        child.cache_clear()
        cost.cache_clear()
    print('credits:',len(c),'maximum:',max(c.values()),'live zones:',len(LIVE))
    print('post tests:',len(LIVE)*len(WPOST)*len(QPOST),dict(stats))
    print('table sha256:',sha256(bytes(c.values())).hexdigest())
    return selected
if __name__=='__main__':audit()
