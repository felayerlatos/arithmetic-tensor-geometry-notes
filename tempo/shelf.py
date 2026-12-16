"""One-wall fast lanes. An independent description of 37 isolated
after-positions and four files. Includes the 14 faster posts of Tide.
"""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from tempo import *
import tide
if not __debug__:raise RuntimeError('Assertions required')

def fixed():
    yield (2,0),(1,0)
    for s in (1,-1):
        for x in range(-2,2):
            if x in (-2,1):yield (x,2*s),(1,-2*s)
            for y in (3,4):yield (x,y*s),(1,-2*s)
        for x in (-1,0):yield (x,3*s),(1,-3*s)
        yield (0,2*s),(1,s)
        for x in (0,1):yield (x,2*s),(2,-s)
        for t in (3,4):yield (1,2*s),(1,-t*s)
        yield (2,s),(0,-2*s)
FILES=tuple(product((-1,0),(-2,2)))
FIXED=tuple(fixed())
PIN={(w,r):v for w,r,v in tide.small()}

def landing(n,w,q,b):
    """Generate the complete first-move menu ≤ 2x+1 in O(1 + output size) work.
    A queen may meet a file via only three rays unless already on that file.
    In the latter case a queen on the file can make Θ(n) fastest moves.
    """
    x,y=b
    if not start(n,w,q,b) or not(x>=4 and y>=2*x+14 and n>=2*y+5):
        raise ValueError('Expected a legal state with 4<=x, 2x+14<=y and 2y+5<=n')
    u=minus(w,b);a,t=minus(q,b)
    def pool():
        yield from FIXED
        for v in FILES:
            if v==u:
                for j in (range(-y,n-y) if a==1 else (t,t+a-1,t-a+1)):
                    if abs(j)>=2 and 0<=y+j<n:yield v,(1,j)
            elif a==1 and abs(t)>=2:yield v,(a,t)
    for v,p in pool():
        m,r=plus(b,v),plus(b,p)
        if q==r and norm(minus(m,w))==1 or w==m and attack(w,q,r) and attack(b,q,r):
            yield 2*x+PIN.get((v,p),1),m,r

def all_marked():
    for v,p in FIXED:
        yield v,p,PIN.get((v,p),1)
    for j in range(-12,13):
        if abs(j)<2:continue
        for v in FILES:yield v,(1,j),PIN.get((v,(1,j)),1)
        yield (2,0),(0,j),2
def verify():
    assert len(set(FIXED))==len(FIXED)==37 and len(PIN)==14
    ledger={(w,q):j for w,q,j in all_marked()}
    assert len(ledger)==147
    cases=0
    for w in box(7,2):
        for q in tide.shadows():
            if q==w:continue
            price=tide.cost(w,q)
            cases+=1
            x,y=q
            marker=y if abs(y)<=12 else 12 if y>0 else -12
            tag=ledger.get((w,(x,marker)))
            assert (price is not None and price<=1)==(tag is not None)
            if tag is not None:assert price==min(tag,1)
    print('Shelf: isolated',len(FIXED),'files',len(FILES),'tested pairs',cases,'vertical decoy file 1')
    return ledger
def requests():
    dest=HERE/'_build/shelf-requests.txt';dest.parent.mkdir(exist_ok=True)
    with dest.open('w',encoding='ascii',newline='\n')as f:
        for x,v,p,h in sorted(set(tide.children(all_marked()))):print(x,*v,*p,h,file=f)
if __name__=='__main__':
    if '--requests' in sys.argv:requests()
    elif len(sys.argv)==8:
        n,x,y,a,c,b,d=map(int,sys.argv[1:]);print(*sorted(landing(n,(x,y),(a,c),(b,d))),sep='\n')
    else:
        verify()
        tide.price_check(all_marked(),'shelf-add.txt')
