"""One physical KQK position for selected matrix multiplication.
White moves first. Coordinates are zero based. Labels on the command line
are nonnegative (0..d**m-1), internally digits 1..d. No packages needed.
Use selector_gpu.py for the independent finite inverse search.
"""
import argparse,json,sys,math
from itertools import product
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import compass
if not __debug__:raise RuntimeError("Use Python without -O")

def law(d):
    if d<2:raise ValueError("d >= 2")
    b=d+1
    return b*b*(b+2),b,b*(b+1),b,b*(b-1)
def terminal(data,h,turn,l,r):
    """Returns one of U_i(a,c'), V_j(y,a'), W_k(c,y')."""
    M,b,c,u,v=data
    weights=(1,b,c)
    x=(h+turn)%3
    return weights[x]*l-weights[(x+2)%3]*r+turn*(u,v,-u-v)[h]
def vertex(d,m,h,t,x,y):
    if not(0<=t<2**m and 0<=x<d**m and 0<=y<d**m):raise ValueError("coordinate out of range")
    data=law(d);a=0;p=1
    for _ in range(m):
        t,s=divmod(t,2);x,l=divmod(x,d);y,r=divmod(y,d)
        a+=p*terminal(data,h,s,l+1,r+1);p*=data[0]
    return a
def board(T,u,v,w,z=0):
    assert max(map(abs,(u,v,w,z)))<=T
    x=4+2*T-2*u;y=22+10*T-2*v
    return 49+24*T,(x+2,y),(9+6*T+2*w,18+6*T+2*z),(x,y)
def place(d,m,i,a,cp,j,y,ap,k,c,yp):
    if m<1:raise ValueError("m >= 1")
    T=law(d)[0]**m-1
    u=vertex(d,m,0,i,a,cp)
    v=vertex(d,m,1,j,y,ap)
    w=vertex(d,m,2,k,c,yp)
    g=board(T,u,v,w)
    num,move=compass.solve(*g)
    ok=i==j==k and a==ap and y==yp and c==cp
    assert (u+v+w==0)==ok and num==2*g[-1][0]+2-int(ok)
    return dict(n=g[0],B=g[-1],W=g[1],Q=g[2],tags=(u,v,w),horizontal=(g[3][0],g[2][1]),
                mate=num,optimal_destination=move[-1],lost_one_move=ok)
def evidence(d,data):
    # Independent of the mixed-box argument. Build the 6 endpoint lists
    # directly, then count all zero sums with multiplicity via complements.
    M=data[0]
    labels=range(1,d+1)
    layers=[]
    for h in range(3):
        tab={}
        for t,x,y in product(range(2),labels,labels):
            w=terminal(data,h,t,x,y)%M
            assert w not in tab,(h,t,x,y)
            tab[w]=(t,x,y)
        layers.append(tab)
    found=0
    for a,(i,l,r)in layers[0].items():
        for b,(j,x,p)in layers[1].items():
            t=layers[2].get((-a-b)%M)
            if t is None:continue
            k,c,yp=t
            assert i==j==k and l==p and r==c and x==yp,(i,j,k,l,r,x,p,c,yp)
            found+=1
    assert found==2*d**3
    return found

def check():
    doc=json.loads((HERE/'selector-results.json').read_text('utf8'))
    print(doc['device'],'GPU answers checked by direct cyclic addition:')
    for u in doc['runs']:
        d=u['width'];m=u['last'];sol=u['answer']
        assert u['start']==d**3 and m==sol[0]
        if d>=4:assert tuple(sol)==law(d)
        assert u['pairs']==sum(max(0,M//2-2*d+1)*max(0,M//2-2*d+2)//2 for M in range(d**3,m+1))
        hits=evidence(d,sol)
        print(f"  d={d:2} M={m:4}   exact support {hits:5} / {8*d**6:8}")
    for d in [2,3,16,32]:evidence(d,law(d))
    print('pairs',sum(r['pairs']for r in doc['runs']),'injective',sum(r['injective']for r in doc['runs']),
          'bytes',sum(r['download_bytes']for r in doc['runs']),'s',round(sum(r['seconds']for r in doc['runs']),3))
    for d in (2,3):
        for z in product(product(range(2),range(d),range(d)),repeat=3):
            place(d,1,*(x for p in z for x in p))
    for d,m in [(2,3),(7,2),(32,12)]:
        i,a=2**m-1,d**m-1
        p=[i,a,0,i,1,a,i,0,1]
        assert place(d,m,*p)['lost_one_move']
        for j in range(9):
            q=p.copy();q[j]=(q[j]+1)%(2**m if j%3==0 else d**m)
            assert not place(d,m,*q)['lost_one_move']
    print('Physical coordinate tests OK; d=32 log(n)/log(hits) limit:',math.log(law(32)[0],2*32**3))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('values',type=int,nargs='*',help='d m i a c_prime j y a_prime k c y_prime')
    args=parser.parse_args()
    if not args.values:check()
    else:print(json.dumps(place(*args.values),indent=2))
