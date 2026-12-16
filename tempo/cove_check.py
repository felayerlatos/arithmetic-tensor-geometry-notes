"""Finite check of the local surplus over R5, independent of the synthesizer.
0-based coordinates, king offsets and post-White queen offsets relative to Black.
This executable is a paper-proof companion, not part of the Lean kernel proof.
"""
from pathlib import Path
from collections import Counter
from itertools import product
from functools import cache
from hashlib import sha256
import sys
DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR))
from tempo import load
if not __debug__:raise RuntimeError('assertions required')
O=(0,0)
def size(p):return max(abs(p[0]),abs(p[1]))
def add(p,q):return p[0]+q[0],p[1]+q[1]
def sub(p,q):return p[0]-q[0],p[1]-q[1]
def project(p,q):return p[0]*q[0]+p[1]*q[1]
def mul(p,a):return a*p[0],a*p[1]
def forms(p):return p[0],p[1],p[0]+p[1],p[0]-p[1]
def line(p):return 0 in forms(p)
directions=tuple(p for p in product((-1,0,1),repeat=2)if p!=O)
base=tuple(p for p in directions if 0 in p)
rays={mul(a,7):a for a in base}
# The axis not stored in an old queen tag is genuinely unrestricted except for
# |r|>8. The relevant signed form is determined unambiguously in this range.
@cache
def tag(r):
    if size(r)<=8:return r
    x,y=r
    if abs(x)<=4:return x,100
    if abs(y)<=4:return 100,y
    if abs(x+y)<=4:return 100,x+y-100
    if abs(x-y)<=4:return 100,100-(x-y)
    return O
def examples():
    # Outside the square of radius 12, at most one form is within [-6,6].
    yield from (v for v in product(range(-12,13),repeat=2) if v!=O)
    for h in range(-6,7):
        yield (h,40);yield (40,h);yield (40,h-40);yield (40,40-h)
    yield 40,20
FAR=tuple(examples())
@cache
def dests(r):
    def ok(q):
        if size(q)>9:return True
        if O!=r and size(r)<=8:return line(sub(q,r))
        # If a common line exists, either its coordinate in q is large
        # or it matches the one stored form of r. No coordinate of r is zero.
        for a,h in zip(forms(r),forms(q)):
            if abs(h)>=5 or h!=0 and a==h:return True
        return False
    return tuple(q for q in FAR if ok(q))
@cache
def holds(r):
    return tuple(q for q in FAR if not line(q) and tag(q)==r)
@cache
def cases(u,walk):
    if u not in rays:
        return tuple((w,size(w)-size(u)) for w in ([add(u,m)for m in directions]if walk else [u])if size(w)>=2)
    a=rays[u];out=[(u,-int(walk))]
    # Post projection 3 or 4: reveal the perpendicular coordinate to Black.
    for h in range(4-int(walk),5):
        for j in range(-7,8):
            w=(h*a[0]+j*a[1],h*a[1]+j*a[0])
            if abs(j)==7:
                # whole tail |j|>=7, switch to a new signed ray
                out.append(((j*a[1],j*a[0]),7-h-int(walk)))
            else:out.append((w,size(w)-h-int(walk)))
    return tuple(out)
@cache
def tasks(u,r):
    needs={}
    for walk in (0,1):
        for w,margin in cases(u,walk):
            for q in (holds(r)if walk else dests(r)):
                if w not in rays and w==q:continue
                if size(q)==1 and (w in rays or size(sub(w,q))>=2):continue # loss of the queen
                needs[w,q]=max(needs.get((w,q),-99),-1-margin)
    return tuple((w,q,v) for (w,q),v in needs.items())
@cache
def after(w,e):
    # Returns (child king tag, child reading - post-White reading).
    if w in rays:return ((w,-project(e,rays[w])),)
    v=sub(w,e)
    if size(v)<2:return ()
    modes=[(v,size(v)-size(w))] if size(v)<=5 else []
    for key,a in rays.items():
        if project(v,a)>=4:modes.append((key,project(v,a)-size(w)))
    return tuple(modes)
@cache
def basic(w,t):
    s=t if size(t)<=3 else O
    c=load()
    if w in rays:return -c[(1,4,2),mul(rays[w],5),s]
    if size(w)<=3:return -c[(1,4,2),w,s]
    return max(project(w,a)-size(w)-c[(1,4,2),mul(a,5),s] for a in base if project(w,a)>=4)
@cache
def options(w,q):
    direct=-1000
    use=[]
    for e in directions:
        if line(sub(q,e)):continue
        t=tag(sub(q,e))
        for u,i in after(w,e):
            d=i+2*e[0]
            direct=max(direct,basic(u,t)+d)
            use.append((e,u,t,d))
    return direct,tuple(use)
def check(filename='cove0.txt'):
    raw=(DIR/filename).read_bytes()
    data={};required={};count=0
    for row in raw.decode('ascii').splitlines():
        x,y,i,j,a,b,h=map(int,row.split())
        z=(x,y);u=(i,j);r=(a,b)
        assert u in rays or 2<=size(u)<=5
        assert r==O or (not line(r) and tag(r)==r)
        assert -10<=h<=5 and (z,u,r) not in data
        data[z,u,r]=h
        for w,q,t in tasks(u,r):
            count+=1
            required[z,w,q]=max(required.get((z,w,q),-99),t+h)
    if Path(filename).name=='brim.txt':
        need=(0,-1,1,1, 1,1,0,1, 1,0,1,1, 1,1,1,2)
        for h,(i,j,a,b) in zip(need,product((-1,1),(-2,2),(2,8),(4,1))):
            assert data[O,(i,j),(a,b)]+2==h
        headline='one-wall natural crossing, fixed d=2'
    elif Path(filename).name=='flint.txt':
        for u,h in zip(((-1,-2),(-2,-1),(3,0),(4,0)),(-1,3,2,5)):
            assert data[O,u,(4,-1)]+size(u)>=h
        for n,(u,r) in enumerate(product(((-1,-2),(-2,-1)),((1,2),(2,3)))):
            assert data[O,u,r]+size(u)>=(-1 if n<3 else 3)
        headline='clock jumps -1 +3 +2 +5; two-bit gate -1 -1 -1 +3'
    else:
        for a,k in zip(((1,0),(-1,0),(0,1),(0,-1)),(1,0,-1,-1)):
            assert data[O,mul(a,7),O]>=k
        headline='bonuses (+x,-x,+y,-y): +1 0 -1 -1'
    # All positions actually used (including the final outside step) have
    # x >= 1, y - x >= 4, N-2y >= 2. Here N=side-1.
    cloud={add(z,f) for z,u,r in data for f in directions+(O,)}
    margins=(max(1-x for x,y in cloud),max(4+x-y for x,y in cloud),max(2+2*y for x,y in cloud))
    direct=0;use=0
    for (z,w,q),want in required.items():
        ready,supplement=options(w,q)
        if ready>=want:
            direct+=1;continue
        if not any(data.get((add(z,e),u,t),-999)+d>=want for e,u,t,d in supplement):
            raise AssertionError(('uncovered',z,w,q,want,ready,supplement))
        use+=1
    print(f'wall: atoms={len(data)} rows={count} distinct={len(required)} R5={direct} local={use} failed=0')
    print('margins x,y-x,N-2y:',margins,headline)
    print('wall certificate sha256:',sha256(raw).hexdigest())
    return data,margins
if __name__=='__main__':check(*sys.argv[1:])
