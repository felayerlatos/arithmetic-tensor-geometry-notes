"""KQK local potential; no tablebase, minimax, or length parameter is consulted.
Coordinates are 0-based; output is a lower bound measured in White moves.
"""
from functools import cache
from itertools import product
from pathlib import Path
from argparse import ArgumentParser

Z=(0,0)
def plus(p,q): return p[0]+q[0],p[1]+q[1]
def minus(p,q): return p[0]-q[0],p[1]-q[1]
def times(p,k): return p[0]*k,p[1]*k
def dot(p,q):return p[0]*q[0]+p[1]*q[1]
def norm(p):return max(abs(p[0]),abs(p[1]))
def ray(p):return 0 in p or abs(p[0])==abs(p[1])
def box(k,lo=0):
    return tuple(p for p in product(range(-k,k+1),repeat=2) if norm(p)>=lo)
DIRS=box(1,1)
AXES=tuple(p for p in DIRS if 0 in p)
LONG=tuple(times(p,5) for p in AXES)
KINGS=box(3,2)+LONG
QUEENS=(Z,)+tuple(p for p in box(3,2) if not ray(p))
ZONES=tuple(product((0,1),range(5),range(3)))
def encode(g,u,r):
    return (ZONES.index(g)*len(KINGS)+KINGS.index(u))*len(QUEENS)+QUEENS.index(r)
def king_tags(u):
    if norm(u)<4:
        return ((u,norm(u)),)
    return tuple((times(a,5),dot(a,u)) for a in AXES if dot(a,u)>=4)
def canonical(n,b):
    hi=n-1
    x,y=b
    fx=-1 if x*2>hi else 1
    fy=-1 if y*2>hi else 1
    i,j=min(x,hi-x),min(y,hi-y)
    f=(fx,fy,i>j)
    m=min(i,j)
    g=(min(1,m),min(4,abs(i-j)),min(2,hi-2*max(i,j)))
    return m,g,f
def transform(f,p):
    x,y=p[0]*f[0],p[1]*f[1]
    return (y,x) if f[2] else (x,y)
def attack(w,q,b):
    # b is the target, hence a king already on b is not a screen.
    x,y=minus(b,q)
    if not ray((x,y)) or not(x or y):return False
    i,j=minus(w,q)
    return not (i*y==j*x and 0<i*x+j*y<x*x+y*y)
def on(n,p):return 0<=p[0]<n and 0<=p[1]<n
def start(n,w,q,b):
    return (n>=3 and all(on(n,p)for p in(w,q,b)) and
            w!=q and q!=b and norm(minus(w,b))>=2 and not attack(w,q,b))
@cache
def load():
    digits=''.join(Path(__file__).with_name("credit.txt").read_text('ascii').split())
    if len(digits)!=len(ZONES)*len(KINGS)*len(QUEENS) or not set(digits)<=set('012345'):
        raise ValueError("wrong credit table")
    return {(g,u,r):int(v) for (g,u,r),v in zip(product(ZONES,KINGS,QUEENS),digits)}
def clock(n,w,q,b):
    if not start(n,w,q,b):raise ValueError('not a legal start')
    m,g,f=canonical(n,b)
    u=transform(f,minus(w,b))
    r=transform(f,minus(q,b))
    d=norm(u)
    if ray(r):
        # the white king screens a ray through b
        bill=5
    else:
        s=r if norm(r)<=3 else Z
        credit=load()
        bill=min(credit[g,v,s]+d-k for v,k in king_tags(u))
    return dict(king=d,rim=m,zone=g,king_rel=u,queen_rel=r,debt=bill,
                Q=d+2*m,phi=max(1,d+2*m-bill))
def phi(n,w,q,b):return clock(n,w,q,b)['phi']
def moves(n,w,q,b):
    for a in DIRS:
        v=plus(w,a)
        if on(n,v) and v!=q and norm(minus(v,b))>=2:yield v,q
        t=plus(q,a)
        while on(n,t) and t!=w and t!=b:
            yield w,t
            t=plus(t,a)
def replies(n,w,q,b):
    for a in DIRS:
        v=plus(b,a)
        if on(n,v) and norm(minus(w,v))>=2 and (v==q or not attack(w,q,v)):yield v
def explain(n,w,q,b):
    info=clock(n,w,q,b)
    rows=[]
    for u,r in moves(n,w,q,b):
        ds=tuple(replies(n,u,r,b))
        if r in ds:
            rows.append((u,r,'capture',r))
        elif not ds:
            if attack(u,r,b):
                if info['phi']>1:raise AssertionError('mate overcharge')
                rows.append((u,r,'mate',0))
            else:
                rows.append((u,r,'stalemate',None))
        else:
            best=max((phi(n,u,r,v),v) for v in ds)
            if best[0]+1<info['phi']:raise AssertionError((n,w,q,b,u,r,best))
            rows.append((u,r,'reply',best))
    return info,rows

if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('data',nargs=7,type=int,metavar='int',help='side Wx Wy Qx Qy Bx By')
    a.add_argument('--replies',action='store_true',help='one defending reply for every White move')
    v=a.parse_args()
    n,x,y,s,t,i,j=v.data
    args=(n,(x,y),(s,t),(i,j))
    if v.replies:
        info,rs=explain(*args)
        print(info)
        for row in rs: print(*row)
    else: print(clock(*args))
